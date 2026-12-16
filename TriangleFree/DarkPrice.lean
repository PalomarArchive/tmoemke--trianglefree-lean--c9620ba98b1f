-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCreditPivots

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

theorem routed_at (h : K ∈ P.routed T X e) : K ∈ P.T ∧ e ∈ K.val :=
  ⟨(mem_chords.mp (mem_routed.mp h).1).1,(mem_routed.mp h).2⟩

def Overloaded (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (X : Word m) :=
  Odd (P.routed T X e).card ∧ ¬ P.Thin T X e

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

/-- At a missing tree edge every routed charge fits when there is no overload.
For odd counts include all completed leaves in the same pair bound. -/
theorem HubPlan.credit_routed (off : X e = false) (room : P.Room T e X)
    (safe : ¬ P.Overloaded T e X) :
    (∑ K ∈ P.routed T X e, P.pagePrice a b K) ≤ P.credit T a b e X := by
  let C := P.routed T X e
  let U := P.fullTips T e X
  have q := (R.budget_pos l he).le
  unfold credit
  simp only [off,Bool.toNat_false,zero_add]
  by_cases odd : Odd (P.routed T X e).card
  · have thin : P.Thin T X e := by
      by_contra no
      exact safe ⟨odd,no⟩
    have hu := thin _ _ (G.links_edge e)
    have hv := thin _ _ (G.links_edge e).symm
    simp only [odd,decide_true,Bool.toNat_true]
    rw [ite_eq_left (by omega)]
    have dis : Disjoint C U := by
      refine disjoint_left.mpr fun K h k => ?_
      exact disjoint_left.mp (P.chords_disjoint_fan T X e (G.edge e).1)
        (mem_routed.mp h).1 (mem_inter.mp k).1
    have small : U.card ≤ 1 := (card_le_card inter_subset_left).trans hu
    have all := R.page_sum l ev he (C ∪ U) (by
      intro K hk
      rcases mem_union.mp hk with h|h
      · exact routed_at h
      · exact fullTips_at h)
    rw [sum_union dis,card_union_of_disjoint dis] at all
    have num : 2 * (((C.card + U.card + 1) / 2 : ℕ) : ℚ) ≤ (C.card : ℚ) + 1 := by
      have par : C.card % 2 = 1 := Nat.odd_iff.mp odd
      exact_mod_cast (show 2 * ((C.card + U.card + 1) / 2) ≤ C.card + 1 by omega)
    change (∑ K ∈ C, P.pagePrice a b K) ≤
      P.budget a b e / 2 * ((C.card : ℚ) - bit false + bit true) -
        bit true * ∑ K ∈ U, P.pagePrice a b K
    rw [show bit false = 0 by rfl,show bit true = 1 by rfl]
    linarith only [all,mul_le_mul_of_nonneg_right num q]
  have even : C.card % 2 ≠ 1 := mt Nat.odd_iff.mpr odd
  simp only [odd,decide_false,Bool.toNat_false,add_zero]
  rw [ite_eq_left ⟨(Nat.le_add_right _ _).trans room.1,(Nat.le_add_right _ _).trans room.2.1⟩]
  have all := R.page_sum l ev he C (fun _ h => routed_at h)
  have num : 2 * (((C.card + 1) / 2 : ℕ) : ℚ) ≤ (C.card : ℚ) := by
    exact_mod_cast (show 2 * ((C.card + 1) / 2) ≤ C.card by omega)
  simp only [bit,Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero,add_zero]
  change (∑ K ∈ C, P.pagePrice a b K) ≤ P.budget a b e / 2 * (C.card : ℚ)
  linarith only [all,mul_le_mul_of_nonneg_right num q]

end TriangleFree.Forest.Model
