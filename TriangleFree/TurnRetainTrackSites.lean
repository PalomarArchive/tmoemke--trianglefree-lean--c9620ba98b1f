-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainTrack

@[expose] public section

namespace TriangleFree.Wiring.TriOrder
open Finset TriangleFree.Wiring.Separation
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {T : Finset G.Page} {P : ↥T}

theorem sites_iff (q : TriOrder P.val) (v : Fin n) :
    v ∈ sites T (.inl P) ↔ ∃ b, q.u b = v := by
  have within : univ.image q.u ⊆ sites T (.inl P) := by
    have link (a b c : Fin 3) (h : G.Links (q.e a) (q.u b) (q.u c)) :
        q.u b ∈ sites T (.inl P) := by
      refine mem_biUnion.mpr ⟨_,q.edge_mem a,?_⟩
      rcases h with h|h <;> simp [h]
    intro i hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl
    · exact link _ _ _ q.frame.F
    · exact link _ _ _ q.frame.E
    exact link _ _ _ q.frame.E.symm
  have eq := eq_of_subset_of_card_le within (by
    rw [card_image_of_injective _ q.vertex_injective,card_univ,Fintype.card_fin]
    exact sites_bound _ _)
  simp [← eq]

end TriangleFree.Wiring.TriOrder
