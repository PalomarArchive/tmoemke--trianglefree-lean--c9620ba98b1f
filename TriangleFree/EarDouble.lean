-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleLayer

@[expose] public section

/-! Count triangle incidences once in a component and once in the open
neighbourhood of a vertex. The second count charges each oriented link
at most once, since its endpoints and the vertex determine a triangle. -/
namespace TriangleFree.Graph.Visible

open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {A : Finset α} {T : Finset (Finset α)}

theorem ear_incidence (T : Finset (Finset α)) (S : Finset α) (k : ℕ)
    (ck : ∀ B ∈ T, (S.filter fun x => x ∈ B).card = k) :
    (∑ x ∈ S, (T.filter fun B => x ∈ B).card) = k * T.card := by
  calc
    _ = ∑ x ∈ S, ∑ B ∈ T, if x ∈ B then 1 else 0 := by simp
    _ = ∑ B ∈ T, k := by
      rw [sum_comm]
      refine sum_congr rfl fun B hB => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ck B hB]
    _ = _ := by simp [Nat.mul_comm]

variable [Fintype α]

theorem ear_in_component {B : Finset α} (h : Reach R A B) : B ⊆ component R A := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,B,h,hx⟩

theorem ear_triples (cover : ∀ B ∈ T, Reach R A B) :
    (∑ x ∈ component R A, (T.filter fun B => x ∈ B).card) = 3 * T.card := by
  apply ear_incidence
  intro B hB
  have eq : ((component R A).filter fun x => x ∈ B) = B := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨ear_in_component (cover B hB) h,h⟩⟩
  rw [eq,(cover B hB).end_tri.1]

theorem ear_rich (cover : ∀ B ∈ T, Reach R A B)
    (h : mass (Link R A) (component R A) (component R A) + 2 ≤
      2 * T.card + 2 * (component R A).card)
    (d : mass (Link R A) (component R A) (component R A) + 4 =
      4 * (component R A).card) :
    ∃ x ∈ component R A, ((component R A).filter (Link R A x)).card ≤
      (T.filter fun B => x ∈ B).card := by
  by_contra! less
  have le : (∑ x ∈ component R A, ((T.filter fun B => x ∈ B).card + 1)) ≤
      mass (Link R A) (component R A) (component R A) :=
    sum_le_sum fun x hx => less x hx
  rw [sum_add_distrib,ear_triples cover] at le
  simp only [sum_const, smul_eq_mul, mul_one] at le
  omega

theorem ear_local (cover : ∀ B ∈ T, Reach R A B) (x : α) :
    let U := (component R A).filter (Link R A x)
    2 * (T.filter fun B => x ∈ B).card ≤ mass (Link R A) U U := by
  let U := (component R A).filter (Link R A x)
  let F := T.filter fun B => x ∈ B
  have sub (B : Finset α) (hB : B ∈ F) (z : α) (hz : z ∈ B) (ne : z ≠ x) : z ∈ U := by
    obtain ⟨ht,hx⟩ := mem_filter.mp hB
    have r := cover B ht
    exact mem_filter.mpr ⟨ear_in_component r hz,ne.symm,B,r,hx,hz⟩
  have count : (∑ y ∈ U, (F.filter fun B => y ∈ B).card) = 2 * F.card := by
    apply ear_incidence
    intro B hB
    have eq : (U.filter fun y => y ∈ B) = B.erase x := by
      ext z
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨(mem_filter.mp h.1).2.1.symm,h.2⟩,fun h => ⟨sub B hB z h.2 h.1,h.2⟩⟩
    obtain ⟨ht,hx⟩ := mem_filter.mp hB
    rw [eq,card_erase_of_mem hx,(cover B ht).end_tri.1]
  change 2 * F.card ≤ mass (Link R A) U U
  rw [← count]
  apply sum_le_sum
  intro y hy
  have xy : x ≠ y := (mem_filter.mp hy).2.1
  apply le_trans _ (card_image_le (s := U.filter (Link R A y)) (f := fun z => ({x,y,z} : Finset α)))
  apply card_le_card
  intro B hB
  obtain ⟨hF,by'⟩ := mem_filter.mp hB
  obtain ⟨ht,bx⟩ := mem_filter.mp hF
  have r := cover B ht
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨xy.symm,by'⟩
  have hpos : 0 < ((B.erase x).erase y).card := by
    rw [card_erase_of_mem hy',card_erase_of_mem bx,r.end_tri.1]
    decide
  obtain ⟨z,hz⟩ := card_pos.mp hpos
  obtain ⟨zy,hz'⟩ := mem_erase.mp hz
  obtain ⟨zx,bz⟩ := mem_erase.mp hz'
  refine mem_image.mpr ⟨z,mem_filter.mpr ⟨sub B hF z bz zx,zy.symm,B,r,by',bz⟩,?_⟩
  apply eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · simp [r.end_tri.1,xy,zx.symm,zy.symm]

theorem ear_double (cover : ∀ B ∈ T, Reach R A B)
    (h : mass (Link R A) (component R A) (component R A) + 2 ≤
      2 * T.card + 2 * (component R A).card)
    (d : mass (Link R A) (component R A) (component R A) + 4 =
      4 * (component R A).card) :
    ∃ x ∈ component R A, let U := (component R A).filter (Link R A x)
    U.card ≤ (T.filter fun B => x ∈ B).card ∧
      2 * (T.filter fun B => x ∈ B).card ≤ mass (Link R A) U U := by
  obtain ⟨x,hx,hf⟩ := ear_rich cover h d
  exact ⟨x,hx,hf,ear_local cover x⟩

theorem ear_double_mass (cover : ∀ B ∈ T, Reach R A B)
    (h : mass (Link R A) (component R A) (component R A) + 2 ≤
      2 * T.card + 2 * (component R A).card)
    (d : mass (Link R A) (component R A) (component R A) + 4 =
      4 * (component R A).card) :
    ∃ x ∈ component R A, let U := (component R A).filter (Link R A x)
    2 * U.card ≤ mass (Link R A) U U := by
  obtain ⟨x,hx,hf,he⟩ := ear_double cover h d
  exact ⟨x,hx,le_trans (Nat.mul_le_mul_left 2 hf) he⟩

end TriangleFree.Graph.Visible
