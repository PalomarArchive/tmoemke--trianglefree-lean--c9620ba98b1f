-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarCountBase

@[expose] public section

/-! Any maximal subfamily containing the seed and meeting the edge bound
is closed under extending a route. The count therefore covers the entire
component, including triangles that introduce no new vertex. -/
namespace TriangleFree.Graph.Visible
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α] {R : α → α → Prop} {A : Finset α}

theorem ear_mass (t : Tri R A) :
    mass (Link R A) (component R A) (component R A) ≤ 4 * (triangles R A).card + 2 := by
  let choices := (triangles R A).powerset.filter fun U =>
    A ∈ U ∧ (U.biUnion offDiag).card ≤ 4 * U.card + 2
  have seed : {A} ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_triangles.mpr t.refl)),
      mem_singleton_self _,?_⟩
    rw [singleton_biUnion,offDiag_card,t.1,card_singleton]
  obtain ⟨U,hu,largest⟩ := choices.exists_max_image Finset.card ⟨_,seed⟩
  obtain ⟨sub,base,cost⟩ := mem_filter.mp hu
  have old := mem_powerset.mp sub
  have closed (B C : Finset α) (b : B ∈ U) (tri : Tri R C) (h : 2 ≤ (B ∩ C).card) :
      C ∈ U := by
    have reach := (mem_triangles.mp (old b)).step tri h
    have ok : insert C U ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,mem_insert_of_mem base,ear_step cost b tri h⟩
      intro D hd
      rcases mem_insert.mp hd with rfl|d
      · exact mem_triangles.mpr reach
      · exact old d
    by_contra no
    have := largest _ ok
    rw [card_insert_of_notMem no] at this
    omega
  have all : triangles R A ⊆ U := by
    intro B hB
    obtain ⟨k,T,r⟩ := mem_triangles.mp hB
    have along (i : ℕ) (hi : i ≤ k) : T i ∈ U := by
      induction i with
      | zero => rwa [r.src]
      | succ i ih => exact closed _ _ (ih (by omega)) (r.all _ hi) (r.next i hi)
    rw [← r.dst]
    exact along k le_rfl
  rw [ear_arcs,Subset.antisymm all old]
  exact cost

theorem ear_count (t : Tri R A)
    (dense : 4 * (component R A).card ≤ mass (Link R A) (component R A) (component R A) + 4) :
    (component R A).card ≤ (triangles R A).card + 1 := by
  have := ear_mass t
  omega

theorem ear_equal (t : Tri R A)
    (dense : mass (Link R A) (component R A) (component R A) + 4 = 4 * (component R A).card) :
    mass (Link R A) (component R A) (component R A) + 2 ≤
      2 * (triangles R A).card + 2 * (component R A).card := by
  have := ear_count t dense.ge
  omega

end TriangleFree.Graph.Visible
