-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCreditBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X M N : Word m} {x : Word m × β}
    {K : G.Page}
variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

theorem HubPlan.credit_under :
    -P.leafTax T a b e X ≤ P.credit T a b e X := by
  by_cases ok : X e = true → (P.routed T X e).Nonempty ∨ P.fullTips T e X = ∅
  · exact (neg_nonpos.mpr (R.leaf_tax_nonneg l ev he X)).trans (R.credit_nonneg l ev he ok)
  obtain ⟨on,bad⟩ := not_imp.mp ok
  have none : P.routed T X e = ∅ := not_nonempty_iff_eq_empty.mp (mt Or.inl bad)
  have nonneg := R.leaf_tax_nonneg l ev he X
  unfold credit
  simp only [on,none,card_empty,Bool.toNat_true,add_zero,show Odd (1 : ℕ) by decide,
    decide_true]
  split
  · simp [bit,leafTax,fullTips]
  exact neg_nonpos.mpr nonneg

theorem HubPlan.credit_backed (room : P.Room T e X) (off : X e = false) (back : P.Backed T e X) :
    P.budget a b e - P.leafTax T a b e X ≤ P.credit T a b e X := by
  have q := (R.budget_pos l he).le
  obtain ⟨pos,thin⟩ := back off
  have num := card_pos.mpr pos
  unfold credit
  simp only [off,Bool.toNat_false,zero_add]
  by_cases odd : Odd (P.routed T X e).card
  · have u := thin odd _ _ (G.links_edge e)
    have v := thin odd _ _ (G.links_edge e).symm
    have r := mul_le_mul_of_nonneg_left
      (show (1 : ℚ) ≤ (P.routed T X e).card by exact_mod_cast num) q
    simp only [odd,decide_true,Bool.toNat_true]
    rw [ite_eq_left (by omega)]
    change _ ≤ P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit false + bit true) -
      bit true * P.leafTax T a b e X
    rw [show bit false = 0 by rfl,show bit true = 1 by rfl]
    linarith only [r]
  have even := mt Nat.odd_iff.mpr odd
  have r := mul_le_mul_of_nonneg_left
    (show (2 : ℚ) ≤ (P.routed T X e).card by
      exact_mod_cast (show 2 ≤ (P.routed T X e).card by omega)) q
  -- With even parity, a zero slot still requires each fan to have at most two members.
  simp only [odd,decide_false,Bool.toNat_false,add_zero]
  rw [ite_eq_left ?_]
  · simp only [bit,Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero,add_zero]
    linarith only [r,R.leaf_tax_nonneg l ev he X]
  exact ⟨(Nat.le_add_right _ _).trans room.1,(Nat.le_add_right _ _).trans room.2.1⟩

theorem HubPlan.credit_floor (room : P.Room T e X) (back : P.Backed T e X) :
    P.budget a b e * (1 - bit (X e)) - P.leafTax T a b e X ≤ P.credit T a b e X := by
  cases h : X e
  · simp only [bit,Bool.false_eq_true,↓reduceIte,sub_zero,mul_one]
    exact
      R.credit_backed l ev he room h back
  simp only [bit,↓reduceIte,sub_self,mul_zero,zero_sub]
  exact R.credit_under l ev he

end TriangleFree.Forest.Model
