-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignPair
public import TriangleFree.PageData

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
/-- Assign at most two demands to opposite ends. Each demand
allows an end and each end is forbidden at most once. -/
theorem leaf_two {α : Type} (A : Finset α) (L R : α → Prop) (small : A.card ≤ 2)
    (one : ∀ i ∈ A, L i ∨ R i)
    (left : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → L i ∨ L j)
    (right : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → R i ∨ R j) :
    ∃ put : α → Bool, Set.InjOn put (↑A : Set α) ∧
      ∀ i ∈ A, (put i = false → L i) ∧ (put i = true → R i) := by
  by_cases big : 1 < A.card
  · obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp big
    have only (k) (hk : k ∈ A) : k = i ∨ k = j := by
      by_contra! h
      exact small.not_gt (two_lt_card_iff.mpr ⟨k,i,j,hk,hi,hj,h.1,h.2,diff⟩)
    have pick : L i ∧ R j ∨ R i ∧ L j := by
      have := one i hi
      have a := one j hj
      have b := left i hi j hj diff
      have c := right i hi j hj diff
      tauto
    rcases pick with ⟨li,rj⟩|⟨ri,lj⟩
    · refine ⟨fun k => decide (k = j),?_,?_⟩
      · intro k hk t ht eq
        rcases only _ hk with rfl|rfl <;> rcases only _ ht with rfl|rfl <;>
          grind
      intro k hk
      rcases only _ hk with rfl|rfl <;> simp [diff,li,rj]
    refine ⟨fun k => decide (k = i),?_,?_⟩
    · intro k hk t ht eq
      rcases only _ hk with rfl|rfl <;> rcases only _ ht with rfl|rfl <;> grind
    intro k hk
    rcases only _ hk with rfl|rfl <;> simp [diff.symm,ri,lj]
  refine ⟨fun i => decide (¬ L i),fun _ hi _ hj _ => card_le_one.mp (le_of_not_gt big) _ hi _ hj,?_⟩
  intro i hi
  simp only [decide_eq_false_iff_not,not_not,decide_eq_true_eq]
  exact ⟨id,(one i hi).resolve_left⟩

end TriangleFree.Forest.Model
