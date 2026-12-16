-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanPick

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates.Reads
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b : Fin n} {T : Finset (Fin n)} {own : Fin k → Fin n}
    {M : Word m} {ι : Fin k → Fin m} {v : ↥T} {U V : Finset (Fin n)}
    {x z : Transcript n m} {J : P.BookGates T own a b} {Z : J.panel.State}
    (read : J.Reads (M ∘ ι) Z) (R : G.TurnRule M)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v.val ∈ G.centers M (reported x) U V)

include read in
theorem hubBits_sum (v : ↥T) :
    (∑ j, bit (J.hubBits Z v j)) = (P.occupied T (M ∘ ι) v.val : ℚ) := by
  rw [← read.load,J.grid.load_hub Z v]
  simp only [hubBits,BookPanel.slots,Nat.cast_sum,Graph.Visible.bit_nat]

include read inj same in
theorem hubSlot_count (v : ↥T) : (∑ j, (J.hubBits Z v j).toNat) =
    (picked (G.slots (G.double M) false v.val) ∩ J.hubGroup ι).card := by
  exact span_count inj same ((read.hubBits_sum v).trans (P.occupied_cast T (M ∘ ι) v.val))

include read inj same hm c ok hv

theorem hubSlot_unit (j : Fin 2) : J.hubSlot ι R Z x v j ≠ 0 → |J.hubSlot ι R Z x v j| = 1 :=
  (span_block R inj hm c ok hv (read.hubSlot_count inj same v)).1 j

theorem hubSlot_total : (∑ j, J.hubSlot ι R Z x v j) =
    ∑ i ∈ P.removed T, (R.signs x v.val false (Fin.castAdd 2 (ι i)) : ℚ) :=
  (span_block R inj hm c ok hv (read.hubSlot_count inj same v)).2.1

theorem hubSlot_changes : (∑ j, sign (J.hubBits Z v) j * |J.hubSlot ι R Z x v j|) =
    ∑ i ∈ P.removed T, diff (G.slots (G.double M) false v.val)
      (starSlots (answer x v.val) false) (Fin.castAdd 2 (ι i)) :=
  (span_block R inj hm c ok hv (read.hubSlot_count inj same v)).2.2

theorem hubSlot_change :
    ∃ u : Word 2, (∀ j, |J.hubSlot ι R Z x v j| = |bit (u j) - bit (J.hubBits Z v j)|) ∧
      (∑ j, bit (u j)) = (P.occupied T (reported x ∘ ι) v.val : ℚ) := by
  let W := J.hubBits Z v
  let s := J.hubSlot ι R Z x v
  let u := fun j => if s j = 0 then W j else !(W j)
  have change (j : Fin 2) : |s j| = |bit (u j) - bit (W j)| ∧
      sign W j * |s j| = bit (u j) - bit (W j) := by
    by_cases h : s j = 0
    · simp [h,u]
    have a : |s j| = 1 := read.hubSlot_unit R inj same hm c ok hv j h
    cases t : W j <;> simp [sign,u,t,h,a,bit]
  refine ⟨u,fun j => (change j).1,?_⟩
  have eq : (∑ j, bit (u j)) - (∑ j, bit (W j)) =
      (P.occupied T (reported x ∘ ι) v.val : ℚ) - (∑ j, bit (W j)) := by
    rw [← sum_sub_distrib,sum_congr rfl (fun j _ => (change j).2.symm)]
    unfold s W
    rw [read.hubSlot_changes R inj same hm c ok hv,span_delta same c ok hv,read.hubBits_sum,
      P.occupied_cast,P.occupied_cast]
    rfl
  exact sub_left_injective eq

end TriangleFree.Forest.Model.BookGates.Reads
