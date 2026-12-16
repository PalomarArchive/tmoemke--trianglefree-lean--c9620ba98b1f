-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubTheorem

@[expose] public section

/-! Aggregate charges on a single edge. Pair arbitrary distinct charged
pages when the path count is even. When it is odd the full set of
completed pages covers every charge and the length term is nonpositive. -/
namespace TriangleFree.Forest.Model
open Graph Finset

theorem page_sum {α : Type} (D : α → ℚ) (Q : ℚ) (U : Finset α)
    (single : ∀ K ∈ U, D K ≤ Q)
    (pair : ∀ K ∈ U, ∀ L ∈ U, K ≠ L → D K + D L ≤ Q) :
    (∑ K ∈ U, D K) ≤ (((U.card + 1) / 2 : ℕ) : ℚ) * Q := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases big : 1 < U.card
    · obtain ⟨K,hK,L,hL,ne⟩ := one_lt_card.mp big
      have hL' := mem_erase.mpr ⟨ne.symm,hL⟩
      let V := (U.erase K).erase L
      have sub : V ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
      have small : V ⊂ U := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hL') (erase_subset _ _)
      have rec' := ih V small (fun J hj => single J (sub hj))
        (fun J hj M hm => pair J (sub hj) M (sub hm))
      have count : (U.card + 1) / 2 = (V.card + 1) / 2 + 1 := by
        unfold V
        rw [card_erase_of_mem hL',card_erase_of_mem hK]
        omega
      rw [← add_sum_erase _ D hK,← add_sum_erase _ D hL',count,Nat.cast_add,Nat.cast_one]
      linarith only [pair K hK L hL ne,rec']
    rcases U.eq_empty_or_nonempty with emp | ⟨K,hK⟩
    · simp [emp]
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hK)
      (by simpa using le_of_not_gt big)
    rw [← eq,card_singleton,sum_singleton]
    norm_num
    exact single K hK

variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {d e : Fin m} {own : Fin m → Fin n}

theorem HubPlan.page_sum (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (U : Finset G.Page) (ok : ∀ K ∈ U, K ∈ P.T ∧ e ∈ K.val) :
    (∑ K ∈ U, P.pagePrice a b K) ≤ (((U.card + 1) / 2 : ℕ) : ℚ) * P.budget a b e := by
  have prices := fun K h => R.prices l ev he (ok K h).1 (ok K h).2
  exact Model.page_sum _ _ U (fun K h => (prices K h).2.2.1)
    (fun K h L g ne => ((prices K h).2.2.2 L (ok L g).1 ne (ok L g).2).2)

theorem HubPlan.bracket (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (p : Bool) (k : ℕ) (parity : Even (k + p.toNat))
    (U C : Finset G.Page) (sub : U ⊆ C) (ok : ∀ K ∈ C, K ∈ P.T ∧ e ∈ K.val)
    (cap : U.card ≤ k) :
    P.budget a b e / 2 * (bit p - (k : ℚ)) + (∑ K ∈ U, P.pagePrice a b K) -
      bit p * (∑ K ∈ C, P.pagePrice a b K) ≤ 0 := by
  have nn : 0 ≤ P.budget a b e := by
    refine add_nonneg (mem_treeEdges.mp he).1.1.le ?_
    split
    · exact P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
    · exact le_rfl
  rw [Nat.even_iff] at parity
  cases p with
  | false =>
    simp only [Bool.toNat_false,Nat.add_zero] at parity
    have count : 2 * (((U.card + 1) / 2 : ℕ) : ℚ) ≤ (k : ℚ) := by
      exact_mod_cast (show 2 * ((U.card + 1) / 2) ≤ k by omega)
    simp only [bit, Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_right count nn,
      R.page_sum l ev he U (fun K h => ok K (sub h))]
  | true =>
    simp only [Bool.toNat_true] at parity
    have one : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 1 ≤ k by omega)
    have le : (∑ K ∈ U, P.pagePrice a b K) ≤ ∑ K ∈ C, P.pagePrice a b K :=
      sum_le_sum_of_subset_of_nonneg sub (fun K h _ =>
        (R.prices l ev he (ok K h).1 (ok K h).2).2.1.le)
    simp only [bit,↓reduceIte,one_mul]
    linarith only [le,mul_le_mul_of_nonneg_left one nn]

end TriangleFree.Forest.Model
