-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftPacket
public import TriangleFree.NetBlocks

@[expose] public section

/-! Translate the three numbered edges of a page into a vertex triangle. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} {G : Graph n m} {e : Fin m} {x y : Fin n}

theorem Links.paint (h : G.Links e x y) (X : Word m) : G.paint X x y = X e := by
  have eq := G.paint_edge X e
  rcases h with h|h <;> rw [h] at eq
  · exact eq
  · rw [paint_symm]; exact eq

def Page.sites (K : G.Page) : Finset (Fin n) :=
  K.val.biUnion (fun e => {(G.edge e).1,(G.edge e).2})

theorem Page.sites_of_mem (K : G.Page) (he : e ∈ K.val) :
    (G.edge e).1 ∈ K.sites ∧ (G.edge e).2 ∈ K.sites :=
  ⟨mem_biUnion.mpr ⟨e,he,by simp⟩,mem_biUnion.mpr ⟨e,he,by simp⟩⟩

end TriangleFree.Graph
