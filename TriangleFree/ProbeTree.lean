-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Comparison

@[expose] public section

/-! A least proper parent exists at each nonempty nonroot node. Testing
a signed sum on every descendant cut suffices to prove conservation. -/
namespace TriangleFree.Trails
open Finset TriangleFree.Dual
variable {m : ℕ}
abbrev Node (m : ℕ) := Finset (Fin m)

structure Hierarchy (L : Finset (Node m)) (up : Node m → Node m) : Prop where
  singles : ∀ i, {i} ∈ L
  parent : ∀ U ∈ L, U.Nonempty → U ≠ univ →
    up U ∈ L ∧ ∀ T ∈ L, (up U ⊆ T ↔ U ⊆ T ∧ U ≠ T)

theorem hierarchy {K : Finset (Node m)} (lam : Compatible K) :
    ∃ (L : Finset (Node m)) (up : Node m → Node m), K ⊆ L ∧ Hierarchy L up := by
  let L := insert (univ : Node m) (withSingles K)
  have hl : Compatible L := by
    intro S hs T ht
    rcases mem_insert.mp hs with rfl | hs
    · exact .inr (.inl (subset_univ _))
    rcases mem_insert.mp ht with rfl | ht
    · exact .inl (subset_univ _)
    exact lam.withSingles S hs T ht
  have choose (U : Node m) : ∃ P : Node m, U.Nonempty → U ≠ univ →
      P ∈ L ∧ ∀ T ∈ L, (P ⊆ T ↔ U ⊆ T ∧ U ≠ T) := by
    by_cases active : U.Nonempty ∧ U ≠ univ
    · let F := L.filter fun T => U ⊆ T ∧ U ≠ T
      have full : univ ∈ F := mem_filter.mpr ⟨mem_insert_self _ _,subset_univ _,active.2⟩
      obtain ⟨P,hP,least⟩ := F.exists_min_image card ⟨_,full⟩
      obtain ⟨p,sub,ne⟩ := mem_filter.mp hP
      refine ⟨P,fun _ _ => ⟨p,fun T ht => ⟨fun h =>
        ⟨Subset.trans sub h,fun eq => ne (Subset.antisymm sub (eq.symm ▸ h))⟩,?_⟩⟩⟩
      rintro ⟨t,nt⟩
      rcases hl P p T ht with pt | tp | dis
      · exact pt
      · exact (eq_of_subset_of_card_le tp (least T (mem_filter.mpr ⟨ht,t,nt⟩))).ge
      · obtain ⟨i,hi⟩ := active.1
        exact (disjoint_left.mp dis (sub hi) (t hi)).elim
    · exact ⟨U,fun h n => (active ⟨h,n⟩).elim⟩
  choose up property using choose
  refine ⟨L,up,fun T h => mem_insert_of_mem (mem_union_left _ h),?_,
    fun U _ => property U⟩
  exact fun i => mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

def below (T U : Node m) : ℤ := if U ⊆ T then 1 else 0

theorem basis {L : Finset (Node m)} (p : Node m → ℤ)
    (test : ∀ T ∈ L, ∑ U ∈ L, p U * below T U = 0) : ∀ T ∈ L, p T = 0 := by
  let bad := L.filter fun T => p T ≠ 0
  intro T ht
  by_contra hp
  obtain ⟨S,hS,least⟩ := bad.exists_min_image card ⟨T,mem_filter.mpr ⟨ht,hp⟩⟩
  obtain ⟨hs,ne⟩ := mem_filter.mp hS
  have z := test S hs
  rw [sum_eq_single_of_mem S hs] at z
  · exact ne (by simpa [below] using z)
  intro U hu nu
  by_cases sub : U ⊆ S
  · have zero : p U = 0 := by
      by_contra nz
      exact nu (eq_of_subset_of_card_le sub (least U (mem_filter.mpr ⟨hu,nz⟩)))
    rw [zero,zero_mul]
  · simp [below,sub]

variable {E : Type} {I : Finset E}

theorem flow_of_tests {L : Finset (Node m)} (s t : E → Node m) (w : E → ℤ)
    (nodes : ∀ i ∈ I, s i ∈ L ∧ t i ∈ L)
    (test : ∀ T ∈ L, ∑ i ∈ I, w i * (below T (t i) - below T (s i)) = 0) :
    ∀ g : Node m → ℤ, ∑ i ∈ I, w i * (g (t i) - g (s i)) = 0 := by
  let p (U : Node m) := ∑ i ∈ I, ((if t i = U then w i else 0) - (if s i = U then w i else 0))
  have eq (g : Node m → ℤ) :
      ∑ U ∈ L, p U * g U = ∑ i ∈ I, w i * (g (t i) - g (s i)) := by
    simp only [p,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp [sub_mul, sum_sub_distrib, (nodes i hi).1, (nodes i hi).2, mul_sub]
  have zero := basis (L := L) p (fun T ht => (eq (below T)).trans (test T ht))
  intro g
  rw [← eq]
  exact sum_eq_zero fun U hu => by rw [zero U hu,zero_mul]

end TriangleFree.Trails
