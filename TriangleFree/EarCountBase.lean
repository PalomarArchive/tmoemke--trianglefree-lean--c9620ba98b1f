-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleLayer
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! Each added triangle shares at least one edge with the old family.
Counting both orientations, this increases the union by at most four. -/
namespace TriangleFree.Graph.Visible
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {A B C : Finset α}

theorem ear_step {U : Finset (Finset α)} (old : (U.biUnion offDiag).card ≤ 4 * U.card + 2)
    (b : B ∈ U) (t : Tri R C) (overlap : 2 ≤ (B ∩ C).card) :
    ((insert C U).biUnion offDiag).card ≤ 4 * (insert C U).card + 2 := by
  by_cases inside : C ∈ U
  · rwa [insert_eq_of_mem inside]
  have sub : (B ∩ C).offDiag ⊆ C.offDiag ∩ U.biUnion offDiag := by
    intro x hx
    exact mem_inter.mpr ⟨offDiag_mono inter_subset_right hx,
      mem_biUnion.mpr ⟨B,b,offDiag_mono inter_subset_left hx⟩⟩
  have two : 2 ≤ (B ∩ C).offDiag.card := by
    rw [offDiag_card]
    have := Nat.mul_le_mul_right (B ∩ C).card overlap
    omega
  have cost := two.trans (card_le_card sub)
  have size := card_union_add_card_inter C.offDiag (U.biUnion offDiag)
  rw [offDiag_card C,t.1] at size
  rw [biUnion_insert,card_insert_of_notMem inside]
  omega

variable [Fintype α]

def triangles (R : α → α → Prop) (A : Finset α) : Finset (Finset α) :=
  Finset.univ.filter (Reach R A)

theorem mem_triangles : B ∈ triangles R A ↔ Reach R A B := by simp [triangles]

theorem ear_arcs (R : α → α → Prop) (A : Finset α) :
    mass (Link R A) (component R A) (component R A) =
      ((triangles R A).biUnion offDiag).card := by
  let S := component R A
  have eq : ((S ×ˢ S).filter fun p => Link R A p.1 p.2) =
      (triangles R A).biUnion offDiag := by
    ext p
    rw [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨_,ne,B,h,x,y⟩
      exact ⟨B,mem_triangles.mpr h,mem_offDiag.mpr ⟨x,y,ne⟩⟩
    · rintro ⟨B,b,h⟩
      obtain ⟨x,y,ne⟩ := mem_offDiag.mp h
      have reach := mem_triangles.mp b
      have sub (v : α) (hv : v ∈ B) : v ∈ S :=
        mem_filter.mpr ⟨mem_univ _,B,reach,hv⟩
      exact ⟨mem_product.mpr ⟨sub _ x,sub _ y⟩,ne,B,reach,x,y⟩
  rw [← eq,card_filter,sum_product]
  exact sum_congr rfl fun x _ => card_filter _ _

end
end TriangleFree.Graph.Visible
