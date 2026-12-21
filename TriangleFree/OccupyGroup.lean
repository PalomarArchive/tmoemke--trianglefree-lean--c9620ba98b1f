-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyGroupBase
public import TriangleFree.OccupyRound

@[expose] public section

/-! A group can be decoded by selecting all its constituent columns.
At a saturated vertex the signs of those columns agree, so a nonzero
constituent is always visible in the sum of its group. -/
namespace TriangleFree.Forest.Tag
open Finset Graph
variable {n m l : ℕ} {β : Type} {G : Graph n m} {ι : Type} [Fintype ι]
  {r s : Vec n} {X Y : Word l} {d : ι → Vec n} {tag : ι → Finset (Fin l)}
  {c : ι → ℚ} {P : Model G β} {x y : Word m × β}
  {S : Finset (Word l)} {F : Word l → ℚ}

private theorem tag_count (h : Columns r s X Y d tag) (U : Finset ι) :
    (U.biUnion tag).card = ∑ i ∈ U, (tag i).card := by
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun a hi hj => ne (h.sep i j a hi hj)

private theorem balanced_sum (h : Columns r s X Y d tag)
    (hr : Pairable r) (hs : Pairable s) (U : Finset ι) :
    Balanced (∑ i ∈ U, d i) (U.biUnion tag).card := by
  choose t ht using (show ∀ i, ∃ t : ℤ, (∑ v, d i v) + ((tag i).card : ℚ) = 2 * (t : ℚ)
    from h.even hr hs)
  refine ⟨∑ i ∈ U, t i,?_⟩
  simp only [Finset.sum_apply]
  rw [tag_count h,sum_comm,Nat.cast_sum,← sum_add_distrib,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => ht i

private theorem visible (h : Columns r s X Y d tag) {v : Fin n} {U : Finset ι}
    {i : ι} (sat : r v = 2 ∨ s v = 2) (hi : i ∈ U) (active : d i v ≠ 0) :
    (∑ j ∈ U, d j) v ≠ 0 := by
  classical
  rw [Finset.sum_apply,← sum_erase_add _ _ hi]
  rcases sat with left|right
  · have a := h.left v left
    have one : d i v < 0 := lt_of_le_of_ne (a i) active
    exact (add_neg_of_nonpos_of_neg (sum_nonpos fun j _ => a j) one).ne
  · have a := h.right v right
    have one : 0 < d i v := lt_of_le_of_ne (a i) active.symm
    exact (add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => a j) one).ne'

theorem group (h : Columns r s X Y d tag) (o : Decode P r s x y S F X Y d tag c) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → Vec n) (t : κ → Finset (Fin l)) (b : κ → ℚ),
      Groups r s X Y e t ∧ Decode P r s x y S F X Y e t b := by
  classical
  obtain ⟨B,cover,sep,small,fit⟩ := round (q := fun i => (tag i).card) h.short
  let e (U : ↥B) := ∑ i ∈ U.val, d i
  let t (U : ↥B) := U.val.biUnion tag
  let b (U : ↥B) := ∑ i ∈ U.val, c i
  have locate (i : ι) : ∃ U : ↥B, i ∈ U.val := by
    have hi : i ∈ B.biUnion id := by rw [cover]; exact mem_univ _
    obtain ⟨U,hu,hU⟩ := mem_biUnion.mp hi
    exact ⟨⟨U,hu⟩,hU⟩
  have unique {i : ι} {U V : ↥B} (hu : i ∈ U.val) (hv : i ∈ V.val) : U = V := by
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (sep U.property V.property ne) hu hv
  have select {i : ι} {U : ↥B} (hu : i ∈ U.val) (D : Finset ↥B) :
      i ∈ D.biUnion Subtype.val ↔ U ∈ D := by
    refine ⟨fun hi => ?_,fun hd => mem_biUnion.mpr ⟨U,hd,hu⟩⟩
    obtain ⟨V,hv,h⟩ := mem_biUnion.mp hi
    rwa [unique hu h]
  have apart (D : Finset ↥B) : Set.PairwiseDisjoint (D : Set ↥B) Subtype.val :=
    fun U _ V _ ne => sep U.property V.property fun eq => ne (Subtype.ext eq)
  have change (D : Finset ↥B) : (∑ i ∈ D.biUnion Subtype.val, d i) = ∑ U ∈ D, e U :=
    sum_biUnion (apart D)
  have credit (D : Finset ↥B) : (∑ i ∈ D.biUnion Subtype.val, c i) = ∑ U ∈ D, b U :=
    sum_biUnion (apart D)
  refine ⟨↥B,inferInstance,e,t,b,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · intro a
    rw [← h.cover]
    constructor
    · rintro ⟨U,hu⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨U,hu⟩ := locate i
      exact ⟨U,mem_biUnion.mpr ⟨i,hu,hi⟩⟩
  · intro U V a hu hv
    obtain ⟨i,iu,ai⟩ := mem_biUnion.mp hu
    obtain ⟨j,jv,aj⟩ := mem_biUnion.mp hv
    obtain rfl := h.sep i j a ai aj
    exact unique iu jv
  · have all : (univ : Finset ↥B).biUnion Subtype.val = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨U,hu⟩ := locate i
      exact mem_biUnion.mpr ⟨U,mem_univ _,hu⟩
    rw [← change,all,h.total]
  · intro U
    unfold t
    rw [tag_count h]
    exact small _ U.property
  · exact fun hr hs U => balanced_sum h hr hs U.val
  · intro v sat U
    unfold e
    rw [Finset.sum_apply]
    exact sum_nonpos fun i _ => h.left v sat i
  · intro v sat U
    unfold e
    rw [Finset.sum_apply]
    exact sum_nonneg fun i _ => h.right v sat i
  · intro D
    have sub : D.image Subtype.val ⊆ B := by
      intro U hu
      obtain ⟨V,_,rfl⟩ := mem_image.mp hu
      exact V.property
    have eq : (D.image Subtype.val).biUnion id = D.biUnion Subtype.val := by
      ext i
      simp
    have bound := fit _ sub
    rw [eq,change,h.total] at bound
    exact bound
  · intro D E A C ha hc flips score sat eq
    rw [← change D,← change E]
    apply o _ _ A C ha hc
    · refine ⟨flips.1,?_⟩
      intro i a hi
      obtain ⟨U,hu⟩ := locate i
      rw [select hu D,select hu E]
      exact flips.2 U a (mem_biUnion.mpr ⟨i,hu,hi⟩)
    · rw [credit,credit]
      exact score
    · intro v full i active
      obtain ⟨U,hu⟩ := locate i
      rw [select hu D,select hu E]
      exact sat v full U (visible h full hu active)
    · rw [change,change]
      exact eq

end TriangleFree.Forest.Tag
