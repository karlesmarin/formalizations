#!/usr/bin/env python3
"""Verifica GHU X en la imagen local de Isabelle y emite un recibo reproducible.
El lote básico prueba el máximo desde el Gram cerrado. Alcance y límites en README.md.
Control local de licencia, autoría y presencia de descripción. No evalúa su contenido.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
IMAGE = "makarius/isabelle:Isabelle2026"
SESSION = "GHU_X_Overlap"
THEORIES = ["GHU_Peaks", "GHU_Profile", "GHU_Rational", "GHU_Split",
            "GHU_Physical", "GHU_Controls", "GHU_Audit"]
DENIED = re.compile(r"\b(?:sorry|oops|admit|axiomatization|axioms|oracle|quick_and_dirty|"
                    r"skip_proof|Skip_Proof|cheat_tac|method_setup|setup|local_setup|"
                    r"ML_file|eval|native_decide|code_reflect)\b", re.I)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8").replace("\r\n", "\n").encode()


def docker(args):
    p = subprocess.run(["docker", *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8", errors="replace", timeout=350)
    return p.returncode, p.stdout


def coverage(sources, names):
    decls = [n for s in sources for n in re.findall(
        r"^(?:lemma|theorem|corollary)\s+([A-Za-z0-9_]+):", s.decode(), re.M)]
    short = [n.rsplit(".", 1)[-1] for n in names]
    require(len(names) == len(set(names)) and sorted(decls) == sorted(short),
            "El inventario de la auditoría no cubre las declaraciones matemáticas")


PUBLIC_HEADER = """(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)"""


def check_header(text, name):
    require(text.startswith(PUBLIC_HEADER + "\n") and text.count("Authors:") == 1,
            "Revisar licencia y autoría en " + name)
    doc = re.match(r"\s*\(\* GHU X\.\s*(.*?)\*\)", text[len(PUBLIC_HEADER):], re.S)
    desc = doc.group(1).strip() if doc else ""
    require(desc and desc.casefold() not in {"todo", "pendiente", "..."},
            "Describir el resultado o la auditoría en " + name)


def ingredients():
    require((BASE / "LICENSE").is_file(), "No se encuentra LICENSE")
    files = {"ROOT": read(BASE / "ROOT")}
    files.update({t + ".thy": read(BASE / (t + ".thy")) for t in THEORIES})
    root = files["ROOT"].decode()
    require("quick_and_dirty = false" in root and "theories " + " ".join(THEORIES) in root,
            "Revisar el inventario de ROOT")
    for t in THEORIES:
        text = files[t + ".thy"].decode()
        check_header(text, t)
        require(f"theory {t}\n" in text, "Cabecera " + t)
        if t != "GHU_Audit":
            require(not DENIED.search(text) and not re.search(r"\bML\b", text),
                    "Orden ajena al lote de pruebas en " + t)
    audit = files["GHU_Audit.thy"].decode()
    require("Thm_Deps.all_oracles" in audit and "else if null deps then ()" in audit,
            "Falta la auditoría transitiva")
    names = re.findall(r'^\s+"([A-Za-z0-9._]+)",?$', audit, re.M)
    require({"ghu_pairs.overlap_classification", "ghu_rational.threshold_stationary",
             "ghu_pairs.rational_overlap", "check_threshold", "check_zero_at_start"}
            <= set(names), "Faltan teoremas de la auditoría")
    coverage([files[t + ".thy"] for t in THEORIES[:-1]], names)
    return files, names


def counterexamples(files):
    source = files["GHU_Controls.thy"].decode()
    mutants = [(r"\<not> summit BA.rho 0 0", "summit BA.rho 0 0", "alineación incorrecta"),
               (r"\<not> has_two_peaks edge.rho", "has_two_peaks edge.rho", "doble pico en la igualdad")]
    lines = {}
    for before, after, description in mutants:
        require(source.count(before) == 1, "Mutación sin objetivo único")
        pos = source.index(before)
        proof = source.index("by ", pos)
        lines[description] = source.count("\n", 0, proof) + 1
        source = source.replace(before, after)
    return dict(files, **{"GHU_Controls.thy": source.encode()}), lines


def check_build(files, failures=None):
    group = BASE.parents[2] / "tmp" / "ghu_x_isabelle"
    if not (BASE.parents[2] / "research").is_dir():
        group = BASE
    group.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="run_", dir=group) as folder:
        source_dir = Path(folder)
        for name, data in files.items():
            (source_dir / name).write_bytes(data)
        script = """
set -eu
mkdir -p "$HOME/.isabelle/etc"
cat > "$HOME/.isabelle/etc/settings" <<'SETTINGS'
ML_OPTIONS32="--minheap 256 --maxheap 1900 --enablegcsharing"
ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms128m -Xmx1024m -Xss8m -XX:ActiveProcessorCount=1"
SETTINGS
Isabelle/bin/isabelle build -v -c -j 1 -o threads=2 -o quick_and_dirty=false -d /k GHU_X_Overlap
"""
        cmd = ["run", "--rm", "--network", "none", "--pull", "never", "--cpus=1",
               "--memory", "3800m", "-v", source_dir.as_posix() + ":/k:ro",
               "--entrypoint", "/bin/bash", IMAGE, "-c", script]
        status, out = docker(cmd)
    print(out, flush=True)
    finished = re.search("^Finished " + SESSION + r" \(", out, re.M)
    if failures is None:
        require(status == 0 and finished and "***" not in out, "La compilación positiva ha fallado")
        for t in THEORIES:
            require(f"theory {SESSION}.{t}" in out, "No se leyó " + t)
        return {"exit": status, "resultado": "Finished " + SESSION, "teorias": THEORIES}
    require(status == 1 and not finished and SESSION + " FAILED" in out,
            "El control negativo no produjo un rechazo válido")
    errors = re.findall(r'At command "by" \(line (\d+) of "/k/GHU_Controls.thy"\)', out)
    # The ML audit depends on these proofs and can repeat their errors.
    require(len(set(failures.values())) == 2 and set(map(int, errors)) == set(failures.values()),
            "No se rechazaron exactamente las dos pruebas alteradas")
    require("Timeout" not in out and "Killed" not in out and "syntax error" not in out,
            "Un error de recursos o sintaxis no valida el control negativo")
    return {"exit": status, "resultado": "rechazados en GHU_Controls.thy", "lineas": failures,
            "sha256_copia_mutada": sha(files["GHU_Controls.thy"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="comparar con el recibo guardado")
    opts = parser.parse_args()
    files, names = ingredients()
    code, img = docker(["image", "inspect", "--format", "{{.Id}}", IMAGE])
    require(code == 0 and re.fullmatch(r"sha256:[0-9a-f]{64}", img.strip()),
            "Se necesita la imagen local " + IMAGE)
    result = {
        "sesion": SESSION, "imagen": IMAGE, "id_imagen": img.strip(),
        "opciones": {"threads": 2, "cpus": 1, "memory": "3800m", "maxheap": 1900,
                     "quick_and_dirty": False, "network": "none", "pull": "never"},
        "sha256_utf8_lf": {f: sha(data) for f, data in files.items()},
        "base": "Fórmulas cerradas de eq:gram-resonancia para Gj, Gk, Dj, Dk positivos.",
        "dominio": "Máximos relativos a D >= 0. La función tiene el mismo valor en -D.",
        "frontera": {
            "delta=48": "F derivable con derivada cero en U, sin máximo ni mínimo allí.",
            "(u²-4)(v²-4)=64": "No hay segundo pico. Control u=v=sqrt(12).",
            "N(1)=0": "Máximo en x=1. Control A=sqrt(5)-2, B=1."},
        "positivo": check_build(files),
        "negativo": check_build(*counterexamples(files)),
        "oraculos_transitivos": {n: [] for n in names},
    }
    receipt = BASE / "recibo.json"
    if opts.check:
        require(json.loads(receipt.read_text(encoding="utf-8")) == result,
                "El recibo guardado no coincide con esta verificación")
    else:
        receipt.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                           encoding="utf-8", newline="\n")
    print(f"OK {SESSION}. {len(names)} declaraciones auditadas, dos mutaciones rechazadas.")


if __name__ == "__main__":
    main()
