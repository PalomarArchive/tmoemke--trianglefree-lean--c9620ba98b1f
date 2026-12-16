-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageEdge

@[expose] public section

namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {w : Fin n}

/-- Four distinct incidences in the union exhaust both capacities.
Multiplicity cannot exceed one on any of them. -/
theorem four_distinct (hm : G.degree M w ≤ 2) (hn : G.degree N w ≤ 2)
    (A : Finset (Fin m)) (count : A.card = 4)
    (inside : ∀ i ∈ A, (∃ x, G.Links i w x) ∧ (M i = true ∨ N i = true)) :
    (∀ i ∈ A, M i ≠ N i) ∧
      ∀ i x, G.Links i w x → (M i = true ∨ N i = true) → i ∈ A := by
  let a := fun i => G.incidence w i * bit (M i) + G.incidence w i * bit (N i)
  have bound (B : Finset (Fin m)) : ∑ i ∈ B, a i ≤ 4 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B) ?_) ?_
    · intro i _ _
      simp only [a,incidence,bit]
      split_ifs <;> norm_num
    simp only [a,sum_add_distrib]
    change G.degree M w + G.degree N w ≤ 4
    linarith
  have one (i x) (h : G.Links i w x) (on : M i = true ∨ N i = true) : 1 ≤ a i := by
    simp only [a,h.incidence]
    rcases on with h|h
    · cases e : N i <;> simp [h,bit]
    cases e : M i <;> simp [h,bit]
  have low (i) (hi : i ∈ A) : 1 ≤ a i := by
    obtain ⟨⟨x,h⟩,on⟩ := inside i hi
    exact one i x h on
  have eq : ∑ _ ∈ A, (1 : ℚ) = 4 := by simp [count]
  constructor
  · intro i hi same
    have lt : 1 < a i := by
      obtain ⟨⟨x,h⟩,on⟩ := inside i hi
      have m : M i = true := on.elim id (same.trans ·)
      simp [a,h.incidence,m,← same,bit]
    exact (sum_lt_sum low ⟨i,hi,lt⟩).not_ge ((bound A).trans eq.ge)
  intro i x h on
  by_contra miss
  have small := bound (insert i A)
  rw [sum_insert miss] at small
  have large := eq.ge.trans (sum_le_sum low)
  linarith only [large,small,one i x h on]

end TriangleFree.Graph
