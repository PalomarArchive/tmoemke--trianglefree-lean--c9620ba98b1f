-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageReserve

@[expose] public section

/-! Count version of reservation exchange with one dummy. This weak
form excludes a dummy move when both inputs are even. -/
namespace TriangleFree.Forest.Model
variable {n m : ℕ} {G : Graph n m} {β : Type}

def Jump (P : Model G β) : Prop :=
  ∀ {i : Fin n} {r s : Vec n} {x y : Word m × β},
    (∀ v, ∃ t : ℕ, r v = t) → (∀ v, ∃ t : ℕ, s v = t) →
    s i < r i → P.Valid r x → P.Valid s y →
      (s i + 2 ≤ r i ∧ P.Output x y r s (r - (slot i + slot i)) (s + (slot i + slot i))) ∨
      (∃ j, j ≠ i ∧ s j < r j ∧ P.Output x y r s (r - (slot i + slot j)) (s + (slot i + slot j))) ∨
      (∃ j, r j < s j ∧ P.Output x y r s (r - slot i + slot j) (s + slot i - slot j)) ∨
      (¬ (Pairable r ∧ Pairable s) ∧ P.Output x y r s (r - slot i) (s + slot i))

end TriangleFree.Forest.Model
