-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireLayout
public import TriangleFree.WireTreePoint

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {T : Finset (Fin n)} {own : Fin m → Fin n}
    {X : Word m} {J : P.BookGates T own a b} {A : J.panel.State}

/-- The hub's actual reference score coincides with its linear charge,
independently of the order of its occupied slots. -/
theorem Reads.hub_value (read : J.Reads X A) (i : ↥T) :
    (J.panel.cell (.inr i)).F (A (.inr i)) = P.hubLinear T own i.val X := by
  have count : (J.grid.slots A i : ℚ) = (P.occupied T X i.val : ℚ) :=
    (J.grid.load_hub A i).symm.trans (read.load i.val)
  rw [hubLinear,← count]
  change (∑ j : Fin (m+2), J.grid.prices i.val j * bit (A (.inr i) j)) =
    J.grid.rate i.val * (J.grid.slots A i : ℚ)
  rw [Fin.sum_univ_add]
  simp only [BookPanel.prices,Fin.append_left,Fin.append_right,zero_mul,sum_const_zero,zero_add,
    BookPanel.slots,Nat.cast_sum,mul_sum,Graph.Visible.bit_nat]

end TriangleFree.Forest.Model.BookGates
