#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check all public statements and implementation types using Lean 4.37's Lake.Check.

After 'lake build Challenge StrongFace', run 'python3 compare.py'. The isolated
build in verify.py supplies its own Lean executable, LEAN_PATH and Challenge.olean.
The two exports are temporary. This checks statements and axioms only.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
CLAIMS = (
    "TriangleFreePublication.exact_bounded_incumbent_cone",
    "TriangleFreePublication.exact_real_incumbent_cone",
    "TriangleFreePublication.short_integral_prices",
    "TriangleFreePublication.exact_optimization_with_real_prices",
    "TriangleFreePublication.exact_optimization_with_lp_programs",
    "TriangleFreePublication.exact_optimization_on_turing_machine",
    "TriangleFreePublication.strong_separation_on_turing_machine",
    "StrongFace.binary_reduction",
    "StrongFace.graph_exposure",
    "StrongFace.real_optimization",
    "StrongFace.exact_real_reduction",
    "StrongFace.graph_registers_rational",
    "StrongFace.optimize_rational",
    "StrongFace.Code.eval_cost",
    "StrongFace.Code.size_compiled",
    "StrongFace.compiled_reduction",
    "StrongFace.solve_correct",
    "StrongFace.solve_rational",
    "StrongFace.clipped_registers",
    "StrongFace.metered_graph_optimization",
)
DEFINITIONS = ("StrongFace.controller", "BitMatch.machine", "StrongFace.Code.compiled")
AXIOMS = ("propext", "Quot.sound", "Classical.choice")

# Lake/CLI/Check.lean, primitiveTargets and builtinTargets in the pinned toolchain.
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat "
    "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
).split()
TARGETS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *CLAIMS, *AXIOMS, *PRIMITIVES, *DEFINITIONS]


def check_config():
    cfg = json.loads((HERE / "comparator.json").read_text(encoding="utf-8"))
    if (cfg["challenge_module"] != "Challenge" or cfg["solution_module"] != "StrongFace"
            or cfg["theorem_names"] != list(CLAIMS) or cfg["definition_names"] != list(DEFINITIONS)
            or cfg["permitted_axioms"] != list(AXIOMS)):
        raise ValueError("Unexpected comparator.json configuration")


# Use the same recursive declaration comparison and axiom checks as Lake.
# Only the three explicitly named implementation definitions are holes.
COMPARE = r"""
import Lake.CLI.Check

open Lake.Check

def main (args : List String) : IO Unit := do
  let config :: challengePath :: solutionPath :: primitives := args
    | throw <| IO.userError "Expected config, two exports and primitive names"
  let cfg : Config ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile config) >>= Lean.fromJson?
  let thms := cfg.theorem_names.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let axs := cfg.permitted_axioms.map String.toName
  let prims := primitives.toArray.map String.toName
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
  IO.ofExcept <| compareAt challenge solution (thms ++ axs) defs prims
  IO.ofExcept <| checkAxioms solution thms defs axs
  for n in thms do IO.println s!"Matched {n}"
  for n in defs do IO.println s!"Matched implementation type {n}"
  IO.println s!"Lake.Check passed for {thms.size} theorems and {defs.size} definitions."
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="use this Lean executable directly with LEAN_PATH")
    parser.add_argument("--challenge-path", type=Path, help="directory with Challenge.olean")
    args = parser.parse_args()
    if args.challenge_path and not args.lean:
        parser.error("--challenge-path requires --lean")
    check_config()
    if args.lean:
        prefix = subprocess.check_output([args.lean, "--print-prefix"], cwd=HERE, text=True).strip()
        exporter = [Path(prefix) / "bin" / "leanexport"]
        lean = args.lean
    else:
        exporter = ["lake", "env", "leanexport"]
        lean = "lean"

    with tempfile.TemporaryDirectory(prefix="trianglefree-compare-") as directory:
        work = Path(directory)
        for module in ("Challenge", "StrongFace"):
            env = os.environ.copy()
            if module == "Challenge" and args.challenge_path:
                paths = [str(args.challenge_path.resolve()), env.get("LEAN_PATH", "")]
                env["LEAN_PATH"] = os.pathsep.join(filter(None, paths))
            with (work / (module + ".ndjson")).open("wb") as stream:
                subprocess.run([*exporter, module, "--", *TARGETS], cwd=HERE, env=env,
                               stdout=stream, check=True)

        driver = work / "CompareExports.lean"
        driver.write_text(COMPARE, encoding="utf-8")
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env.pop("LEAN_SRC_PATH", None)
        subprocess.run([lean, "-j1", "--run", driver, HERE / "comparator.json",
                        work / "Challenge.ndjson", work / "StrongFace.ndjson", *PRIMITIVES],
                       cwd=HERE, env=env, check=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
