-- SPDX-License-Identifier: Apache-2.0
import TriangleFree
import Lean

open Lean

/- Inspect the declarations in every imported project module, including private
lemmas and compiler-generated proofs. Traverse proof dependencies transitively. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if mod.getRoot == `TriangleFree then
      IO.println s!"MODULE {mod}"
      for name in md.constNames do
        if let some ci := env.find? name then
          if ci.isTheorem then
            let axs ← Lean.collectAxioms name
            for ax in axs do
              unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
                throwError "Unexpected axiom {ax} in {name}"
            let userName := (Lean.privateToUserName? name).getD name
            if !userName.isInternal then
              IO.println s!"THEOREM {userName} {axs}"
            count := count + 1
  if count == 0 then throwError "No project proofs found"
  IO.println s!"AUDITED {count}"
