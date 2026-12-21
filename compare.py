#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare the elaborated public claims in two independent Lean processes.

First build Solution.lean and Challenge.lean. Run this script from the
package root. The default uses Lake. For a manually staged build use
--lean lean with LEAN_PATH set to the directories containing the objects.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CLAIMS = [
    "TriangleFreePublication.exact_bounded_incumbent_cone",
    "TriangleFreePublication.exact_real_incumbent_cone",
    "TriangleFreePublication.short_integral_prices",
    "TriangleFreePublication.exact_optimization_with_real_prices",
    "TriangleFreePublication.exact_optimization_with_lp_programs",
    "TriangleFreePublication.exact_optimization_on_turing_machine",
    "TriangleFreePublication.strong_separation_on_turing_machine",
]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


# The independent comparison checks the statements and all local constants
# they mention, recursively. Imported constants are identified by their
# qualified names and defining module in the same pinned upstream libraries.
# The separate proof audit covers every theorem used in the solution.
DUMP = r'''
import Lean
import Lean.Idbg
open Lean

def cmpOrigin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | none => Name.anonymous
  | some idx => env.header.moduleNames[idx.toNat]!

def cmpBody (info : ConstantInfo) : Json :=
  match info with
  | .defnInfo d => Json.mkObj [("definition", Idbg.exprToJson d.value)]
  | .inductInfo i => Json.mkObj [("inductive", toJson i.ctors), ("parameters", toJson i.numParams),
      ("indices", toJson i.numIndices), ("mutual", toJson i.all)]
  | .ctorInfo c => Json.mkObj [("constructor", toJson c.induct), ("index", toJson c.cidx),
      ("parameters", toJson c.numParams), ("fields", toJson c.numFields)]
  | .recInfo r => Json.mkObj [("recursor", toJson r.all),
      ("rules", Json.arr (r.rules.toArray.map fun rule =>
        Json.arr #[toJson rule.ctor, toJson rule.nfields, Idbg.exprToJson rule.rhs]))]
  | .thmInfo _ => Json.str "theorem"
  | .axiomInfo _ => Json.str "axiom"
  | .opaqueInfo _ => Json.str "opaque"
  | .quotInfo _ => Json.str "quotient"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let src : Name := `TARGET
  if src == `Challenge then
    for m in env.header.moduleNames do
      unless #[`Lean,`Lake,`Init,`Std,`Mathlib,`Cslib,`Batteries,`Qq,`Aesop,`ProofWidgets,
        `Plausible,`ImportGraph,`LeanSearchClient,`Cli,`Challenge].contains m.getRoot do
        throwError "Unexpected challenge import {m}"
  else if env.header.moduleNames.contains `Challenge then
    throwError "The solution imports the challenge"
  let raw ← IO.FS.readFile "comparator.json"
  let j ← IO.ofExcept (Json.parse raw)
  let names ← IO.ofExcept (j.getObjValAs? (List String) "theorem_names")
  let mut seen : NameSet := {}
  let mut todo : List Name := []
  for name in names do
    let n := name.toName
    let some info := env.find? n | throwError "Missing theorem {n}"
    unless info.isTheorem && cmpOrigin env n == src do
      throwError "Expected {n} to be a theorem of {src}"
    if src == `Solution then
      for ax in ← collectAxioms n do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {n}"
    let params := Json.arr (info.levelParams.toArray.map Idbg.nameToJson)
    IO.println <| "PUBLIC_SHAPE " ++ (Json.arr #[Idbg.nameToJson n, params, Idbg.exprToJson info.type]).compress
    todo := info.type.getUsedConstants.toList ++ todo
  repeat
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    let p := cmpOrigin env n
    if p != src then
      IO.println <| "PUBLIC_SHAPE " ++ (Json.arr #[Idbg.nameToJson n, Idbg.nameToJson p]).compress
      continue
    let some info := env.find? n | throwError "Missing dependency {n}"
    let body := cmpBody info
    if body.getStr?.isOk then throwError "Unexpected kind for {n} ({body})"
    let params := Json.arr (info.levelParams.toArray.map Idbg.nameToJson)
    IO.println <| "PUBLIC_SHAPE " ++ (Json.arr #[Idbg.nameToJson n, params, Idbg.exprToJson info.type, body]).compress
    todo := info.getUsedConstantsAsSet.toList ++ todo
'''


def remove_binder_names(obj):
    # Lean uses de Bruijn indices for bound occurrences. Generated binder
    # names may contain the name of the source file and have no semantic role.
    for key in ("lam", "forallE", "letE"):
        if key in obj:
            obj[key].pop("name", None)
    return obj


def dotted(name):
    if name is None:
        return ""
    (tag, (parent, leaf)), = name.items()
    if tag not in ("str", "num"):
        raise ValueError(f"Unexpected Lean name tag {tag}")
    return ".".join(part for part in (dotted(parent), str(leaf)) if part)


def snapshot(module, args):
    source = f"import {module}\n" + DUMP.replace("TARGET", module)
    env = os.environ.copy()
    if args.lean:
        command = [args.lean]
        if module == "Challenge" and args.challenge_path:
            path = str(args.challenge_path.resolve())
            path += os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else ""
            env["LEAN_PATH"] = path
    else:
        command = ["lake", "env", "lean"]
    command += ["-j1", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"]
    run = subprocess.run(command, cwd=HERE, env=env, input=source, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    records = {}
    diagnostics = []
    for line in run.stdout.splitlines():
        if line.startswith("PUBLIC_SHAPE "):
            name, *payload = json.loads(line[len("PUBLIC_SHAPE "):], object_hook=remove_binder_names)
            key = json.dumps(name, sort_keys=True)
            if key in records:
                raise RuntimeError(f"Duplicate declaration {dotted(name)}")
            records[key] = payload
        elif line:
            diagnostics.append(line)
    if run.returncode:
        raise RuntimeError(f"Lean inspection of {module} failed\n" + "\n".join(diagnostics))
    if not set(CLAIMS).issubset({dotted(json.loads(key)) for key in records}):
        raise RuntimeError(f"Missing theorem statement in {module}")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="use this Lean executable directly with LEAN_PATH")
    parser.add_argument("--challenge-path", type=Path, help="directory with Challenge.olean")
    args = parser.parse_args()
    if args.challenge_path and not args.lean:
        parser.error("--challenge-path requires --lean")
    config = json.loads((HERE / "comparator.json").read_text(encoding="utf-8"))
    if (config["challenge_module"] != "Challenge" or config["solution_module"] != "Solution"
            or config["theorem_names"] != CLAIMS or config["definition_names"]
            or set(config["permitted_axioms"]) != ALLOWED):
        raise ValueError("Unexpected comparator.json configuration")
    left = snapshot("Challenge", args)
    right = snapshot("Solution", args)
    mismatches = [dotted(json.loads(key)) for key in sorted(left.keys() | right.keys())
                  if left.get(key) != right.get(key)]
    if mismatches:
        raise RuntimeError("Public statement or dependency mismatch: " + ", ".join(mismatches))
    for theorem in CLAIMS:
        print("Matched", theorem)
    print(f"Compared {len(left)} declaration records. All seven proofs use only permitted axioms.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
