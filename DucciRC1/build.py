"""Check or compile the Ducci modules in a separate Lean 4.37.0-rc1 tree."""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
REPO = HERE.parent
VARIANTS = HERE / "variants"
TOOLCHAIN = "leanprover/lean4:v4.37.0-rc1"
LEAN_COMMIT = "0b77e12952ad39077d80d8bd6b66d601f225c321"
TAU_COMMIT = "f98bd9c3c208db35fc8f57a4d28b8c152fb83008"
MATHLIB_COMMIT = "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"
PREFIX = "Formalizations.Dynamics.Ducci."
ROOTS = (PREFIX + "DucciIIConexiones", PREFIX + "DucciIII")
IMPORT = re.compile(r"^[ \t]*(?:public +)?(?:meta +)?import +(?:all +)?([\w.]+)", re.M)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify_checkout(path, commit):
    git = ["git", "--no-optional-locks", "-C", str(path)]
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    head = subprocess.check_output([*git, "rev-parse", "--verify", "HEAD"], env=env)
    check(head.decode().strip() == commit, f"Wrong revision in {path.name}, expected {commit}")
    diff = subprocess.run([*git, "diff", "--quiet", "--no-ext-diff", "HEAD", "--"], env=env)
    check(diff.returncode == 0, f"Expected an unchanged checkout of {path.name}")


def libraries(tau, tau_lib):
    verify_checkout(tau, TAU_COMMIT)
    manifest = json.loads((tau / "lake-manifest.json").read_bytes())
    packages = tau / manifest["packagesDir"]
    revisions = {p["name"]: p["rev"] for p in manifest["packages"]}
    check(revisions.get("mathlib") == MATHLIB_COMMIT, "Unexpected Mathlib pin")
    for tree in (HERE, tau, packages / "mathlib"):
        check((tree / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Wrong lean-toolchain")
    paths = [tau_lib]
    for name, commit in sorted(revisions.items()):
        root = packages / name
        verify_checkout(root, commit)
        lib = root / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
    check(not any((lib / "Formalizations").exists() for lib in paths),
          "The dependency path must not supply Formalizations modules")
    return paths


def stem(module):
    check(re.fullmatch(r"\w+(?:\.\w+)*", module), f"Invalid module name {module}")
    return Path(*module.split("."))


def sources(paths):
    """Select exactly the local import closure of the two entry points."""
    data, deps, used, external = {}, {}, set(), set()
    todo = list(ROOTS)
    while todo:
        module = todo.pop()
        if module in data:
            continue
        check(module.startswith(PREFIX), f"Unexpected import {module}")
        relative = stem(module).with_suffix(".lean")
        variant = VARIANTS / relative.name
        if relative.parent == stem(PREFIX[:-1]) and variant.is_file():
            used.add(variant)
            source = variant
        else:
            source = REPO / relative
        text = source.read_text(encoding="utf-8-sig")
        imports = set(IMPORT.findall(text))
        deps[module] = sorted(d for d in imports if d.startswith(PREFIX))
        external.update(imports.difference(deps[module]))
        todo.extend(deps[module])
        data[module] = text
    check(used == set(VARIANTS.rglob("*.lean")), "Unreachable RC1 module")
    check(PREFIX + "DucciIIITauCeti" in data, "Missing Chebotarev bridge")
    for dep in sorted(external):
        check(dep.startswith(("Mathlib.", "TauCeti.")), f"Unexpected dependency {dep}")
        check(any((lib / stem(dep).with_suffix(".olean")).is_file() for lib in paths),
              f"Build the dependency {dep} before running this script")
    return data, deps


def check_axioms(module, text, output):
    expected = re.findall(r"^#print axioms\s+(\S+)", text, re.M)
    reports = re.findall(
        r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output, re.M,
    )
    check(sorted(expected) == sorted(name for name, _ in reports),
          f"Missing or unexpected axiom report in {module}")
    for name, report in reports:
        axioms = {s.strip() for s in report.split(",") if s.strip()}
        extra = axioms - {"propext", "Classical.choice", "Quot.sound"}
        check(not extra, f"Unexpected axioms for {name}: {sorted(extra)}")
    return len(reports)


def compile_all(lean, paths, build, data, deps, jobs):
    build.mkdir(parents=True, exist_ok=False)
    src, lib = build / "src", build / "lib"
    for name, text in data.items():
        dest = src / stem(name).with_suffix(".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8", newline="\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *paths])),
               LEAN_NUM_THREADS="1", PATH=str(lean.parent) + os.pathsep + os.environ.get("PATH", ""))

    def compile_one(name):
        obj = lib / stem(name).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "-j", "1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
               "-o", obj, stem(name).with_suffix(".lean")]
        run = subprocess.run(cmd, cwd=src, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = run.stdout.decode("utf-8", errors="replace")
        failed = run.returncode or not obj.is_file() or "sorryAx" in output or "uses 'sorry'" in output
        if failed or "warning:" in output:
            print(output, file=sys.stderr, flush=True)
        check(not failed, f"Compilation failed for {name}")
        return name, check_axioms(name, data[name], output)

    graph = TopologicalSorter(deps)
    graph.prepare()
    ready, running, count, audits = [], set(), 0, 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            ready.extend(sorted(graph.get_ready()))
            while ready and len(running) < jobs:
                running.add(pool.submit(compile_one, ready.pop()))
            complete, running = wait(running, return_when=FIRST_COMPLETED)
            for future in complete:
                name, checks = future.result()
                audits += checks
                graph.done(name)
                count += 1
                if count % 10 == 0 or name in ROOTS:
                    print(f"{count}/{len(data)} modules compiled, including {name}", flush=True)
    check(count == len(data), "Incomplete build")
    print(f"Checked {audits} axiom reports.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path, help="Local Lean executable")
    parser.add_argument("--tau", required=True, type=Path, help="Local TauCeti checkout")
    parser.add_argument("--tau-lib", type=Path, help="Override the directory containing TauCeti/*.olean")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 9))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="Check all inputs without building")
    mode.add_argument("--build", type=Path, help="New directory outside both repositories")
    args = parser.parse_args()
    lean, tau = args.lean.resolve(), args.tau.resolve()
    tau_lib = (args.tau_lib or tau / ".lake/build/lib/lean").resolve()
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    check("version 4.37.0-rc1," in version and LEAN_COMMIT in version, "Wrong Lean binary")
    paths = libraries(tau, tau_lib)
    data, deps = sources(paths)
    tuple(TopologicalSorter(deps).static_order())
    print(f"{version}\n{len(data)} Ducci modules", flush=True)
    if args.build:
        build = args.build.resolve()
        check(not any(build.is_relative_to(p) for p in (REPO, tau, tau_lib)),
              "Use a fresh build directory outside the source and dependency trees")
        compile_all(lean, paths, build, data, deps, args.jobs)
        print("Both entry points compiled successfully.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
