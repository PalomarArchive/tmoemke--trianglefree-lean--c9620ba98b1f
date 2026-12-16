-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalShape

@[expose] public section

/-! A choice throughout a path within the current exterior fiber. -/
namespace TriangleFree.Search.Position
variable {m : ℕ}

def GateTrack.Flex (t : GateTrack m) (S : Finset (Word m)) (F : Word m → ℝ)
    (f : Word m → Word m) :=
  ∀ i p z, t i p z → ∀ A, MaxWord S F A → f A i = false → ∀ b : Bool,
    ∃ U, MaxWord S F U ∧ f U = f A ∧ z U ∧ p.1 U = b

end TriangleFree.Search.Position
