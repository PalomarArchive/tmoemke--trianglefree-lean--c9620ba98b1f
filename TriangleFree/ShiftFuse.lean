-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftBase
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-! Partition the changes into a minimum number of small blocks. Two
blocks with opposite signs at any coordinate could be merged, so
the resulting partition is conformal on all coordinates simultaneously. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {ι : Type} [Fintype ι] {d : ι → Vec n}

namespace Fuse
variable [DecidableEq ι] {B : Finset (Finset ι)} {U V : Finset ι}

structure Parts (d : ι → Vec n) (B : Finset (Finset ι)) : Prop where
  cover : B.biUnion id = univ
  separate : Set.PairwiseDisjoint (B : Set (Finset ι)) id
  short : ∀ U ∈ B, Step (∑ a ∈ U, d a)

theorem start (small : ∀ a, Step (d a)) : Parts d (univ.image fun a => {a}) := by
  constructor
  · ext a
    simp
  · intro U hu V hv ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have neq : i ≠ j := by rintro rfl; exact ne rfl
    exact disjoint_singleton_left.mpr (fun h => neq (mem_singleton.mp h))
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    simpa using small i

theorem Parts.coarsen (p : Parts d B) (hU : U ∈ B) (hV : V ∈ B)
    (ne : U ≠ V) (short : Step (∑ a ∈ U ∪ V, d a)) :
    ∃ C, Parts d C ∧ C.card < B.card := by
  let D := (B.erase U).erase V
  have sm : D.card + 1 < B.card := by
    have a := card_erase_add_one hU
    have b := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hV⟩ : V ∈ B.erase U)
    unfold D
    omega
  have dis (X : Finset ι) (h : X ∈ D) : Disjoint (U ∪ V) X := by
    obtain ⟨xv,x⟩ := mem_erase.mp h
    obtain ⟨xu,hx⟩ := mem_erase.mp x
    exact disjoint_union_left.mpr ⟨p.separate hU hx xu.symm,p.separate hV hx xv.symm⟩
  have sub : D ⊆ B := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  refine ⟨insert (U ∪ V) D, ⟨?_,?_,?_⟩,(card_insert_le _ _).trans_lt sm⟩
  · apply Subset.antisymm (subset_univ _)
    intro a ha
    rw [← p.cover] at ha
    obtain ⟨X,hx,ax⟩ := mem_biUnion.mp ha
    by_cases u : X = U
    · subst X
      exact mem_biUnion.mpr ⟨_,mem_insert_self _ _,mem_union_left _ ax⟩
    by_cases v : X = V
    · subst X
      exact mem_biUnion.mpr ⟨_,mem_insert_self _ _,mem_union_right _ ax⟩
    exact mem_biUnion.mpr ⟨X,mem_insert_of_mem (mem_erase.mpr
      ⟨v,mem_erase.mpr ⟨u,hx⟩⟩),ax⟩
  · intro X hx Y hy diff
    rcases mem_insert.mp hx with x | x <;> rcases mem_insert.mp hy with y | y
    · exact (diff (x.trans y.symm)).elim
    · subst X; exact dis _ y
    · subst Y; exact (dis _ x).symm
    · exact p.separate (sub x) (sub y) diff
  · intro X hx
    rcases mem_insert.mp hx with rfl | h
    · exact short
    · exact p.short X (sub h)

theorem round (small : ∀ a, Step (d a)) :
    ∃ B, Parts d B ∧ ∀ U ∈ B, Fits (∑ a ∈ U, d a) (∑ a, d a) := by
  classical
  let choices := univ.filter (Parts d)
  have ex : choices.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,start small⟩⟩
  obtain ⟨B,hB,least⟩ := choices.exists_min_image card ex
  have p := (mem_filter.mp hB).2
  let f (U : Finset ι) := ∑ a ∈ U, d a
  have same (U : Finset ι) (hu : U ∈ B) (V : Finset ι) (hv : V ∈ B)
      (i : Fin n) (lo : f U i < 0) (hi : 0 < f V i) : False := by
    have ne : U ≠ V := by rintro rfl; exact lo.not_ge hi.le
    have short : Step (∑ a ∈ U ∪ V, d a) := by
      rw [sum_union (show Disjoint U V from p.separate hu hv ne)]
      exact Step.fuse (p.short _ hu) (p.short _ hv) i lo hi
    obtain ⟨C,hC,lt⟩ := p.coarsen hu hv ne short
    exact lt.not_ge (least C (mem_filter.mpr ⟨mem_univ _,hC⟩))
  have eq : ∑ a, d a = ∑ U ∈ B, f U := by
    rw [← p.cover, sum_biUnion p.separate]
    rfl
  refine ⟨B,p,?_⟩
  intro U hu i
  change min 0 ((∑ a, d a) i) ≤ f U i ∧ f U i ≤ max 0 ((∑ a, d a) i)
  rw [eq,Finset.sum_apply,← sum_erase_add _ _ hu]
  rcases lt_trichotomy (f U i) 0 with neg | zero | pos
  · have le : ∑ V ∈ B.erase U, f V i ≤ 0 := sum_nonpos fun V hv =>
      le_of_not_gt (same U hu V (mem_erase.mp hv).2 i neg)
    exact ⟨(min_le_right _ _).trans (add_le_of_nonpos_left le),neg.le.trans (le_max_left _ _)⟩
  · rw [zero]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  · have le : 0 ≤ ∑ V ∈ B.erase U, f V i := sum_nonneg fun V hv =>
      le_of_not_gt fun h => same V (mem_erase.mp hv).2 U hu i h pos
    exact ⟨(min_le_left _ _).trans pos.le,(le_add_of_nonneg_left le).trans (le_max_right _ _)⟩

end Fuse

theorem fuse (small : ∀ a, Step (d a)) (i : Fin n) (neg : (∑ a, d a) i < 0) :
    ∃ U : Finset ι, Step (∑ a ∈ U, d a) ∧ (∑ a ∈ U, d a) i < 0 ∧
      Fits (∑ a ∈ U, d a) (∑ a, d a) ∧
      ((∀ a, EvenStep (d a)) → EvenStep (∑ a ∈ U, d a)) := by
  classical
  obtain ⟨B,p,all⟩ := Fuse.round small
  have ex : ∃ U ∈ B, (∑ a ∈ U, d a) i < 0 := by
    by_contra! no
    apply neg.not_ge
    rw [← p.cover, sum_biUnion p.separate, Finset.sum_apply]
    exact sum_nonneg no
  obtain ⟨U,hu,lt⟩ := ex
  refine ⟨U,p.short _ hu,lt,all _ hu,?_⟩
  intro even
  choose t ht using (show ∀ a, ∃ t : ℤ, ∑ v, d a v = 2 * (t : ℚ) from even)
  refine ⟨∑ a ∈ U, t a,?_⟩
  simp only [Finset.sum_apply]
  rw [sum_comm]
  simp only [ht,Int.cast_sum,mul_sum]

end TriangleFree.Forest
