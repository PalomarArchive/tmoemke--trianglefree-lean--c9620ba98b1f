-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubCharges

@[expose] public section

/-! Local lower bound for representing a selection in one book.
A counts pages assigned to this partner, L the completed leaf pages.
In the odd case a single completed leaf fits beside the assigned pages
inside the same even capacity. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {d e : Fin m} {own : Fin m → Fin n}

theorem HubPlan.book_forward (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (h : Bool) (C : ℕ) (A L : Finset G.Page) (V F : ℚ)
    (disj : Disjoint A L) (cap : A.card ≤ C)
    (ok : ∀ K ∈ A ∪ L, K ∈ P.T ∧ e ∈ K.val)
    (selected : h = true → A = ∅ ∧ L = ∅)
    (score :
      (F + bit (decide (Odd (h.toNat+C))) *
        (P.budget a b e / 2 - ∑ K ∈ L, P.pagePrice a b K) ≤ V ∧ (Odd C → L.card ≤ 1)) ∨
      (h = false ∧ C = 1 ∧ A = ∅ ∧ F - P.budget a b e / 2 ≤ V)) :
    (∑ K ∈ A, P.pagePrice a b K) ≤ P.budget a b e / 2 * ((C : ℚ) - bit h) + V - F := by
  rcases score with ⟨le,small⟩|⟨rfl,rfl,rfl,le⟩
  case inr =>
    norm_num [bit]
    linarith only [le]
  have nn : 0 ≤ P.budget a b e := by
    refine add_nonneg (mem_treeEdges.mp he).1.1.le ?_
    split
    · exact P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
    · exact le_rfl
  cases h with
  | true =>
    obtain ⟨rfl,rfl⟩ := selected rfl
    simp only [sum_empty,sub_zero,Bool.toNat_true] at le
    simp only [sum_empty,bit,↓reduceIte]
    by_cases zero : C = 0
    · subst C
      norm_num [bit,Nat.odd_iff] at le ⊢
      linarith only [le]
    have one : (1:ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
    have pos : 0 ≤ bit (decide (Odd (1+C))) := by unfold bit; split <;> norm_num
    have sc := mul_nonneg pos (div_nonneg nn (by norm_num : (0:ℚ) ≤ 2))
    have weight := mul_nonneg (div_nonneg nn (by norm_num : (0:ℚ) ≤ 2)) (sub_nonneg.mpr one)
    linarith only [le,sc,weight]
  | false =>
    simp only [Bool.toNat_false,zero_add] at le
    simp only [bit,Bool.false_eq_true,↓reduceIte,sub_zero]
    by_cases odd : Odd C
    · simp [bit,odd] at le
      have count : 2 * ((((A ∪ L).card + 1) / 2 : ℕ) : ℚ) ≤ (C : ℚ) + 1 := by
        have sz := small odd
        rw [card_union_of_disjoint disj]
        rw [Nat.odd_iff] at odd
        exact_mod_cast (show 2 * ((A.card + L.card + 1) / 2) ≤ C + 1 by omega)
      have bound := R.page_sum l ev he (A ∪ L) ok
      rw [sum_union disj] at bound
      linarith only [le,bound,mul_le_mul_of_nonneg_right count nn]
    · simp [bit,odd] at le
      have count : 2 * (((A.card + 1) / 2 : ℕ) : ℚ) ≤ (C : ℚ) := by
        rw [Nat.odd_iff] at odd
        exact_mod_cast (show 2 * ((A.card + 1) / 2) ≤ C by omega)
      have bound := R.page_sum l ev he A (fun K hK => ok K (mem_union_left _ hK))
      linarith only [le,bound,mul_le_mul_of_nonneg_right count nn]

end TriangleFree.Forest.Model
