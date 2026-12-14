#!/usr/bin/env python3
"""Comprueba la deducción temporal de GHU X en la copia local de HOL-Analysis y AFP.
El resultado matemático y las limitaciones se detallan en ../README.md.
Control local de licencia, autoría y presencia de descripción. No evalúa su contenido.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import tempfile

BASE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("verificar_base", BASE.parent / "verificar.py")
base = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(base)
SESSION = "GHU_X_Time"
AFP_THEORIES = ("Laplace_Transform_Library", "Piecewise_Continuous", "Existence")
DEFAULT_AFP = "afp/thys/Laplace_Transform"


def prepare():
    files, _ = base.ingredients()
    for name in ("ROOT", "GHU_Time.thy", "GHU_Time_Audit.thy"):
        files["time/" + name] = base.read(BASE / name)
        if name.endswith(".thy"):
            base.check_header(files["time/" + name].decode(), name)
    theory = files["time/GHU_Time.thy"].decode()
    base.require(not base.DENIED.search(theory) and not re.search(r"\bML\b", theory),
                 "Orden ajena a la prueba temporal")
    audit = files["time/GHU_Time_Audit.thy"].decode()
    names = re.findall(r'^\s+"([A-Za-z0-9._]+)",?$', audit, re.M)
    base.require("Thm_Deps.all_oracles" in audit and "else if null deps then ()" in audit and
                 {"ghu_pairs.gram_time_open", "ghu_pairs.gram_time_closed", "temporal_diagonal",
                  "ghu_pairs.os_time_open", "ghu_pairs.time_classification"} <= set(names),
                 "Revisar la auditoría de la integral")
    base.coverage([files["time/GHU_Time.thy"]], names)
    return files, names


def change(files):
    source = files["time/GHU_Time.thy"].decode()
    edits = [("omitir la conjugación de la onda k", "cnj (wave h k n t)", "(wave h k n t)",
              "lemma wave_pair:", "by (subst h[symmetric])"),
             ("quitar el factor 2 del numerador OS", "2*(Complex g D)^2 + (of_real a)^2",
              "(Complex g D)^2 + (of_real a)^2", "lemma os_two_denominators:", "by (simp add: field_simps algebra_simps)")]
    lines = {}
    for description, before, after, lemma, proof in edits:
        base.require(source.count(before) == 1, "Mutación sin objetivo único")
        line = source.index(proof, source.index(lemma))
        lines[description] = source.count("\n", 0, line) + 1
        source = source.replace(before, after)
    diag = source.index("using wn by (simp add: divide_simps", source.index("lemma os_diagonal:"))
    downstream = {"diagonal OS sin el factor 2": source.count("\n", 0, diag) + 1}
    return dict(files, **{"time/GHU_Time.thy": source.encode()}), (lines, downstream)


def check_build(files, afp, cache, failures=None):
    group = base.BASE.parents[2] / "tmp" / "ghu_x_isabelle"
    if not (base.BASE.parents[2] / "research").is_dir():
        group = BASE
    group.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="time_", dir=group) as folder:
        src = Path(folder)
        (src / "time").mkdir()
        for name, data in files.items():
            (src / name).write_bytes(data)
        script = """
set -eu
mkdir -p "$HOME/.isabelle/etc"
cat > "$HOME/.isabelle/etc/settings" <<'SETTINGS'
ML_OPTIONS32="--minheap 256 --maxheap 2350 --enablegcsharing"
ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms128m -Xmx1024m -Xss8m -XX:ActiveProcessorCount=1"
SETTINGS
h=polyml-5.9.2_x86_64_32-linux
dest="$HOME/.isabelle/heaps/$h"
mkdir -p "$dest/log"
cp "/cache/heaps/$h/HOL-Analysis" "$dest/"
cp "/cache/heaps/$h/log/HOL-Analysis.db" "$dest/log/"
Isabelle/bin/isabelle build -v -c -j 1 -o threads=2 -o quick_and_dirty=false \
    -d /k -d /laplace -d /k/time GHU_X_Time || {
    rc=$?
    Isabelle/bin/isabelle build_log -H Error GHU_X_Time
    exit "$rc"
}
"""
        cmd = ["run", "--rm", "--network", "none", "--pull", "never", "--cpus=1",
               "--memory", "4200m", "-v", src.as_posix() + ":/k:ro",
               "-v", afp.as_posix() + ":/laplace:ro", "-v", cache + ":/cache:ro",
               "--entrypoint", "/bin/bash", base.IMAGE, "-c", script]
        status, out = base.docker(cmd)
    print(out, flush=True)
    finished = re.search("^Finished " + SESSION + r" \(", out, re.M)
    if failures is None:
        base.require(status == 0 and finished and "***" not in out, "Error en la compilación positiva")
        core = ["GHU_X_Overlap." + t for t in base.THEORIES[:5]]
        lap = ["Laplace_Transform." + t for t in AFP_THEORIES]
        all_theories = core + lap + [SESSION + ".GHU_Time", SESSION + ".GHU_Time_Audit"]
        for t in all_theories:
            base.require("theory " + t in out, "No se leyó " + t)
        return {"exit": status, "resultado": "Finished " + SESSION, "teorias": all_theories}
    errors = re.findall(r'At command "by" \(line (\d+) of "/k/time/GHU_Time.thy"\)', out)
    lines, downstream = failures
    expected = set(lines.values()) | set(downstream.values())
    base.require(status == 1 and not finished and SESSION + " FAILED" in out and
                 "Timeout" not in out and "Killed" not in out and "syntax error" not in out and
                 len(expected) == 3 and set(map(int, errors)) == expected,
                 "Verificar ambos rechazos y la consecuencia en la diagonal OS")
    return {"exit": status, "resultado": "rechazados en GHU_Time.thy", "lineas": lines,
            "consecuencias": downstream,
            "sha256_copia_mutada": base.sha(files["time/GHU_Time.thy"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--afp", type=Path, default=Path(os.getenv("AFP_LAPLACE", DEFAULT_AFP)),
                        help="directorio de la sesión Laplace_Transform")
    parser.add_argument("--cache", default="isabelle_home", help="volumen local con HOL-Analysis")
    opts = parser.parse_args()
    base.require(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]*", opts.cache), "Nombre de volumen inválido")
    afp = opts.afp.resolve(strict=True)
    afp_hashes = {t: base.sha(base.read(afp / t)) for t in
                  ["ROOT", *(a + ".thy" for a in AFP_THEORIES)]}
    code, img = base.docker(["image", "inspect", "--format", "{{.Id}}", base.IMAGE])
    base.require(code == 0 and re.fullmatch(r"sha256:[0-9a-f]{64}", img.strip()),
                 "Se requiere la imagen local " + base.IMAGE)
    code, _ = base.docker(["volume", "inspect", "--format", "{{.Name}}", opts.cache])
    base.require(code == 0, "Falta el volumen local con el heap HOL-Analysis")
    files, names = prepare()
    result = {
        "sesion": SESSION, "imagen": base.IMAGE, "id_imagen": img.strip(),
        "opciones": {"threads": 2, "cpus": 1, "memory": "4200m", "maxheap": 2350,
                     "quick_and_dirty": False, "network": "none", "pull": "never"},
        "sha256_utf8_lf": {f: base.sha(data) for f, data in files.items()},
        "afp_laplace_transform_sha256_utf8_lf": afp_hashes,
        "base": "Propagación diagonal, aceptación constante y cuatro parámetros positivos.",
        "dominio": "Tiempo propio t > 0 y t >= 0. Centros reales, maximización en D >= 0.",
        "alcance": "Derivación SS y OS. Clasificación de máximos para el solapamiento SS.",
        "positivo": check_build(files, afp, opts.cache),
        "oraculos_transitivos": {n: [] for n in names},
    }
    altered, failures = change(files)
    result["negativo"] = check_build(altered, afp, opts.cache, failures)
    receipt = BASE / "recibo.json"
    if opts.check:
        base.require(json.loads(receipt.read_text(encoding="utf-8")) == result,
                     "El recibo guardado no coincide con esta verificación")
    else:
        receipt.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                           encoding="utf-8", newline="\n")
    print(f"OK {SESSION}. {len(names)} declaraciones auditadas, dos mutaciones rechazadas.")


if __name__ == "__main__":
    main()
