-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyParity
public import TriangleFree.OccupySelectCost
public import TriangleFree.OccupySelectGroup

@[expose] public section

/-! Lift the exchange on individual bits to two selections of whole
groups. The two selections agree on singletons and may differ on pairs. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {l : ℕ} {S : Finset (Word l)} {F : Word l → ℚ} {X Y : Word l}
    {ι : Type} [Fintype ι] [DecidableEq ι] {tag : ι → Finset (Fin l)} {j : ι}

theorem select (ex : Exchange S F) (hx : X ∈ S) (hy : Y ∈ S)
    (cover : ∀ a, (∃ i, a ∈ tag i) ↔ X a ≠ Y a)
    (sep : ∀ i k a, a ∈ tag i → a ∈ tag k → i = k)
    (small : ∀ i, (tag i).card ≤ 2) (one : (tag j).card = 1) (c : ι → ℚ) :
    ∃ (k : ι) (D E : Finset ι) (A C : Word l), k ≠ j ∧ (tag k).card = 1 ∧ A ∈ S ∧ C ∈ S ∧
      (∀ a, X a = Y a → A a = X a ∧ C a = Y a) ∧
      (∀ i, (tag i).card < 2 → (i ∈ D ↔ i = j ∨ i = k) ∧ (i ∈ E ↔ i = j ∨ i = k)) ∧
      (∀ i, ∀ a ∈ tag i, (A a ≠ X a ↔ i ∈ D) ∧ (C a ≠ Y a ↔ i ∈ E)) ∧
      F X + F Y ≤ F A + F C - (∑ i ∈ D, c i) + (∑ i ∈ E, c i) := by
  let B := univ.image tag
  have cov (a : Fin l) : a ∈ B.biUnion id ↔ X a ≠ Y a := by
    rw [← cover a,mem_biUnion]
    constructor
    · rintro ⟨U,hU,h⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hU
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨tag i,mem_image_of_mem tag (mem_univ i),h⟩
  have dis : Set.PairwiseDisjoint (B : Set (Finset (Fin l))) id := by
    intro U hU V hV ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hU
    obtain ⟨k,_,rfl⟩ := mem_image.mp hV
    exact disjoint_left.mpr fun a hi hk => ne (congrArg tag (sep i k a hi hk))
  have sm : ∀ U ∈ B, U.card ≤ 2 := by
    intro U hU
    obtain ⟨i,_,rfl⟩ := mem_image.mp hU
    exact small i
  obtain ⟨a,first⟩ := card_eq_one.mp one
  have mem : {a} ∈ B := mem_image.mpr ⟨j,mem_univ _,first⟩
  obtain ⟨b,A,C,ne,mb,hA,hC,fixed,single,both,score⟩ :=
    parity ex hx hy cov dis sm mem (groupPrice tag c)
  obtain ⟨k,_,second⟩ := mem_image.mp mb
  have diff : k ≠ j := by
    rintro rfl
    exact ne (singleton_inj.mp (second.symm.trans first))
  obtain ⟨D,d1,d2,d0⟩ := select_group (A := A) (X := X) sep first second
    (fun t ht => (single t ht).1) (fun U hU s hs t ht => (both U hU s hs t ht).1)
  obtain ⟨E,e1,e2,e0⟩ := select_group (A := C) (X := Y) sep first second
    (fun t ht => (single t ht).2) (fun U hU s hs t ht => (both U hU s hs t ht).2)
  rw [groupPrice_sum c d2 d0,groupPrice_sum c e2 e0] at score
  exact ⟨k,D,E,A,C,diff,by rw [second,card_singleton],hA,hC,fixed,
    fun i hi => ⟨d1 i hi,e1 i hi⟩,fun i t ht => ⟨d2 i t ht,e2 i t ht⟩,score⟩

end TriangleFree.Forest.Tag
