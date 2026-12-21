#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the released Lean sources in isolation and audit their theorem dependencies."""

import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
FRONTIER = "f18cfe4f675c142f9502e3cc33191ad2d4212ee0"
LP = ("RationalLP", "LPTests")
FULL = LP + ("TriangleFree", "BitMatch", "Solution", "Protocol", "Manuscript",
             "GraphTests", "GraphAudit", "MachineTests")
LP_THEOREMS = ("RationalLP.qfeas_spec", "RationalLP.qfeas_time", "RationalLP.turing_machine")
THEOREMS = LP_THEOREMS + (
    "BitMatch.turing_machine", "BitMatch.unconditional",
    "BitMatch.Rank.separator_spec", "BitMatch.Rank.separator_time",
    "TriangleFreePublication.exact_bounded_incumbent_cone",
    "TriangleFreePublication.exact_real_incumbent_cone",
    "TriangleFreePublication.short_integral_prices",
    "TriangleFreePublication.exact_optimization_with_real_prices",
    "TriangleFreePublication.exact_optimization_with_lp_programs",
    "TriangleFreePublication.exact_optimization_on_turing_machine",
    "TriangleFreePublication.strong_separation_on_turing_machine")
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)\s*(?:--.*)?$")


def rel(name):
    return Path(*name.split(".")).with_suffix(".lean")


def run(argv, env, cwd=ROOT):
    p = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, text=True)
    if p.returncode:
        print(p.stdout, file=sys.stderr)
        p.check_returncode()
    return p.stdout.strip()


def check_pins(env):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = ROOT / manifest["packagesDir"]
    pins = {item["name"].strip("«»"): item["rev"] for item in manifest["packages"]}
    if pins.get("cslib-frontier") != FRONTIER:
        raise SystemExit("Incorrect CSLib Frontier revision in Lake manifest")
    for package, revision in pins.items():
        path = packages / package
        if run(["git", "rev-parse", "HEAD"], env, path) != revision:
            raise SystemExit(f"Unexpected checkout of {package}, expected {revision}")
        if run(["git", "status", "--porcelain", "--untracked-files=no"], env, path):
            raise SystemExit(f"Tracked changes in {path}")
    return pins


def prepare(env, external, reuse):
    # Lake installs the pinned public packages. Only the external objects are reused.
    run(["lake", "env", "printenv", "LEAN_PATH"], env)
    pins = check_pins(env)
    if external and not reuse:
        subprocess.run(["lake", "build", *["+" + m for m in sorted(external)]],
                       check=True, cwd=ROOT, env=env)
    check_pins(env)
    paths = run(["lake", "env", "printenv", "LEAN_PATH"], env).split(os.pathsep)
    paths = [(ROOT / p).resolve() for p in paths if p]
    old = (ROOT / ".lake/build/lib/lean").resolve()
    paths = [p for p in paths if p != old]
    for path in paths:
        if any((path / name).exists() or (path / (name + ".olean")).exists()
               for name in (*FULL, "Challenge")):
            raise SystemExit(f"Unexpected local project artifact on the dependency path {path}")
    for m in sorted(external):
        if not any((p / rel(m).with_suffix(".olean")).is_file() for p in paths):
            raise SystemExit(f"Missing dependency object {m}. Run the default build to obtain it.")
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths)
    return pins


def stage(src, targets):
    todo = list(targets)
    deps, hashes, external = {}, {}, set()
    while todo:
        name = todo.pop()
        if name in deps:
            continue
        path = rel(name)
        data = (ROOT / path).read_bytes()
        hashes[name] = hashlib.sha256(data).hexdigest()
        if src:
            (src / path).parent.mkdir(parents=True, exist_ok=True)
            (src / path).write_bytes(data)
        deps[name] = set()
        for line in data.decode("utf-8").splitlines():
            match = IMPORT.fullmatch(line)
            if not match:
                if re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s", line):
                    raise SystemExit(f"Unsupported import in {path}: {line}")
                continue
            mod = match[1]
            root = mod.split(".")[0]
            if root in targets:
                deps[name].add(mod)
                todo.append(mod)
            elif root in {"Mathlib", "Cslib", "CslibFrontier"}:
                external.add(mod)
            elif root not in {"Lean", "Init", "Std"}:
                raise SystemExit(f"Unexpected dependency {mod} in {path}")
    order = list(graphlib.TopologicalSorter(deps).static_order())
    for name in targets:
        folder = ROOT / name
        if folder.is_dir():
            for module in folder.rglob("*.lean"):
                mod = ".".join(module.relative_to(ROOT).with_suffix("").parts)
                if mod not in deps:
                    raise SystemExit(f"Uncovered local module {mod}. Add it to the relevant umbrella.")
    for name in ("RationalLP", "TriangleFree", "BitMatch"):
        if name in targets:
            print(name, "modules:", sum(m.split(".")[0] == name for m in order))
    print(f"{len(order)} local modules, {len(external)} direct external Lean imports", flush=True)
    return deps, order, hashes, external


AUDIT = """
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if mod.getRoot == `Challenge then throwError "Challenge imported in the proof"
    if #[ROOTS].contains mod.getRoot then
      modules := modules + 1
      for name in md.constNames do
        if let some ci := env.find? name then
          if ci.isAxiom then throwError "Local axiom {name}"
          if ci.isTheorem then
            let axs ← Lean.collectAxioms name
            for ax in axs do
              unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
                throwError "Unexpected axiom {ax} in {name}"
            count := count + 1
  if count == 0 then throwError "No local theorem declarations"
  IO.println s!"Audited {count} theorem declarations across {modules} local modules"

"""


def write_audit(path, lp_only=False):
    """Emit the same standalone Lean audit used at the end of the build."""
    targets = LP if lp_only else FULL
    text = "".join(f"import {m}\n" for m in targets)
    text += AUDIT.replace("ROOTS", ", ".join("`" + m for m in targets))
    text += "".join(f"#print axioms {n}\n" for n in (LP_THEOREMS if lp_only else THEOREMS))
    Path(path).write_text(text, encoding="utf-8")


def compile_local(work, env, lean, deps, jobs):
    src, out, logs = work / "src", work / "lib", work / "logs"
    out.mkdir()
    logs.mkdir()
    env = dict(env, LEAN_PATH=str(out) + os.pathsep + env["LEAN_PATH"])
    flags = [lean, "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]

    def compile_one(name):
        p = rel(name)
        obj = out / p.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = [*flags, "-o", obj, p]
        log = logs / (name + ".log")
        with log.open("wb") as stream:
            proc = subprocess.run(cmd, env=env, cwd=src, stdout=stream, stderr=subprocess.STDOUT)
        if proc.returncode:
            print(log.read_text(encoding="utf-8", errors="replace")[-5000:], file=sys.stderr)
            raise SystemExit(f"Failed {name}. See {log}")
        return name

    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    done, ready, running = 0, [], set()
    with futures.ThreadPoolExecutor(jobs) as pool:
        while graph.is_active():
            ready.extend(sorted(graph.get_ready()))
            while ready and len(running) < jobs:
                running.add(pool.submit(compile_one, ready.pop()))
            finished, running = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for task in finished:
                mod = task.result()
                graph.done(mod)
                done += 1
                print(f"[{done}/{len(deps)}] {mod}", flush=True)

    result = run([*flags, "CheckAxioms.lean"], env, src)
    (logs / "CheckAxioms.log").write_text(result + "\n", encoding="utf-8")
    print(result)
    if f"across {len(deps)} local modules" not in result:
        raise SystemExit("Incomplete local module audit")


def stage_comparison(folder):
    """The statement file lives outside the compiled proof's import path."""
    hashes, external = {}, set()
    for name in ("Challenge.lean", "compare.py", "comparator.json"):
        data = (ROOT / name).read_bytes()
        hashes[name] = hashlib.sha256(data).hexdigest()
        if folder:
            folder.mkdir(exist_ok=True)
            (folder / name).write_bytes(data)
        if name == "Challenge.lean":
            for line in data.decode("utf-8").splitlines():
                match = IMPORT.fullmatch(line)
                if match:
                    mod = match[1]
                    root = mod.split(".")[0]
                    if root in {"Mathlib", "Cslib", "CslibFrontier"}:
                        external.add(mod)
                    elif root not in {"Lean", "Init", "Std"}:
                        raise SystemExit(f"Unexpected dependency {mod} in Challenge")
    return hashes, external


def compare(work, env, lean):
    """Compile the statement independently and compare it to the checked solution."""
    folder, logs = work / "challenge", work / "logs"
    warnings = run([lean, "-j1", "-DautoImplicit=false", "-o", "Challenge.olean",
                    "Challenge.lean"], env, folder)
    (logs / "Challenge.log").write_text(warnings + "\n", encoding="utf-8")
    comparison_env = dict(env, LEAN_PATH=str(work / "lib") + os.pathsep + env["LEAN_PATH"])
    report = run([sys.executable, "-B", "compare.py", "--lean", str(lean),
                  "--challenge-path", str(folder)], comparison_env, folder)
    (logs / "Compare.log").write_text(report + "\n", encoding="utf-8")
    print(report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lp-only", action="store_true", help="check the standalone LP library and tests")
    parser.add_argument("--reuse-dependencies", action="store_true",
                        help="use prebuilt, trusted external Lake objects at the pinned revisions")
    parser.add_argument("--dry-run", action="store_true", help="check the local source plan without downloading or building")
    parser.add_argument("--output", type=Path, help="new directory for sources, logs and objects")
    parser.add_argument("-j", "--jobs", type=int, default=2, help="parallel local Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    targets = LP if args.lp_only else FULL
    if args.dry_run:
        stage(None, targets)
        if not args.lp_only:
            stage_comparison(None)
        print("Source plan only. No packages downloaded, no compilation or axiom check.")
        return
    work = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix="trianglefree-"))
    if args.output:
        work.mkdir(parents=True)
    print(f"Output directory: {work}", flush=True)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    version = run(["lean", "--version"], env)
    if LEAN not in version:
        raise SystemExit(f"Expected Lean 4.37.0 at {LEAN}, got {version}")
    print(version)
    src = work / "src"
    src.mkdir()
    deps, order, hashes, external = stage(src, targets)
    comparison = {}
    if not args.lp_only:
        comparison, extra = stage_comparison(work / "challenge")
        external.update(extra)
    write_audit(src / "CheckAxioms.lean", args.lp_only)
    pins = prepare(env, external, args.reuse_dependencies)
    plan = dict(lean=version, dependencies=pins, reuse_dependencies=args.reuse_dependencies,
                targets=targets, lake=sorted(external),
                modules=order, source_sha256=hashes, comparison_sha256=comparison)
    (work / "plan.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    lean = Path(run(["lean", "--print-prefix"], env)) / "bin" / "lean"
    compile_local(work, env, lean, deps, args.jobs)
    if not args.lp_only:
        compare(work, env, lean)
    print("Verified RationalLP" if args.lp_only else "Verified RationalLP, triangle-free optimization and strong separation")


if __name__ == "__main__":
    main()
