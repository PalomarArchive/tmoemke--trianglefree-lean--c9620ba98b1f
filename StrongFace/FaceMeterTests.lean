-- SPDX-License-Identifier: Apache-2.0
module

import StrongFace.FaceCodeMain
meta import StrongFace.FaceCodeMain

/-! Small tests of the compiled controller and its interpreter. -/
namespace StrongFace.Tests

private def checkMeter {m : ℕ} (p : Z m) : Bool :=
  let oracle : Z m → Z m := fun q i => if q i < 0 then 0 else 1
  let r := reduceWith oracle (fun z => decide (0 ≤ p ⬝ᵥ z))
  decide (r.2 ≤ Code.steps m) &&
    (List.finRange m).all (fun i => (r.1 i).sign == (p i).sign)

#guard checkMeter (0 : Z 0)
#guard checkMeter ![-1]
#guard checkMeter ![2^1024, -1]
#guard checkMeter ![0, 1]

end StrongFace.Tests
