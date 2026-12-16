-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Shifts

@[expose] public section

/-! Recover group choices from bit changes. Empty groups are never
selected. Distinct indices with nonempty tags cannot name the same bit. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {l : ℕ} {ι : Type} [Fintype ι] {X A : Word l}
    {tag : ι → Finset (Fin l)} {j k : ι} {a b : Fin l}

theorem select_group (sep : ∀ i k a, a ∈ tag i → a ∈ tag k → i = k)
    (first : tag j = {a}) (second : tag k = {b})
    (single : ∀ t, {t} ∈ univ.image tag → (A t ≠ X t ↔ t = a ∨ t = b))
    (together : ∀ U ∈ univ.image tag, ∀ s ∈ U, ∀ t ∈ U, A s ≠ X s ↔ A t ≠ X t) :
    ∃ D : Finset ι, (∀ i, (tag i).card < 2 → (i ∈ D ↔ i = j ∨ i = k)) ∧
      (∀ i, ∀ t ∈ tag i, A t ≠ X t ↔ i ∈ D) ∧ (∀ i, tag i = ∅ → i ∉ D) := by
  classical
  let D := univ.filter fun i => ∃ t ∈ tag i, A t ≠ X t
  have present (i : ι) : tag i ∈ univ.image tag := mem_image_of_mem tag (mem_univ _)
  have pick (i : ι) (t : Fin l) (ht : t ∈ tag i) : A t ≠ X t ↔ i ∈ D := by
    constructor
    · exact fun h => mem_filter.mpr ⟨mem_univ _,t,ht,h⟩
    · intro h
      obtain ⟨s,hs,diff⟩ := (mem_filter.mp h).2
      exact (together _ (present i) s hs t ht).mp diff
  refine ⟨D,?_,pick,fun i h => by simp [D,h]⟩
  intro i small
  constructor
  · intro h
    obtain ⟨t,ht,diff⟩ := (mem_filter.mp h).2
    have eq : tag i = {t} := Eq.symm (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr ht) (by rw [card_singleton]; omega))
    have mem : {t} ∈ univ.image tag := mem_image.mpr ⟨i,mem_univ _,eq⟩
    rcases (single t mem).mp diff with rfl|rfl
    · exact Or.inl (sep i j _ ht (by simp [first]))
    · exact Or.inr (sep i k _ ht (by simp [second]))
  · rintro (rfl|rfl)
    · exact (pick _ a (by simp [first])).mp
        ((single a (mem_image.mpr ⟨_,mem_univ _,first⟩)).mpr (.inl rfl))
    · exact (pick _ b (by simp [second])).mp
        ((single b (mem_image.mpr ⟨_,mem_univ _,second⟩)).mpr (.inr rfl))

end TriangleFree.Forest.Tag
