-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnToGuardBase
public import TriangleFree.ShiftFaces

@[expose] public section

/-! Each required page keeps two opposite exclusive edges in the same
packet, so every union of packets preserves that page in both colors. -/
namespace TriangleFree.Graph
open Visible Finset

variable {n m : ℕ} (G : Graph n m) {X Y : Word m} {A : Finset (Fin n)}
    {F : Turn.Family (Fin n)} {r : Turn.Plan (Fin n)}

theorem turn_packets
    (inside : ∀ B ∈ F, Reach (G.unionAdj X Y) A B)
    (use : Turn.Uses (G.paint X) F r)
    (hit : ∀ B ∈ F, Turn.Hits r B)
    (anti : ∀ x y z, r x y z →
      G.paint X x y ≠ G.paint Y x y ∧ G.paint X x z ≠ G.paint Y x z) :
    ∃ B : Finset (Finset (Fin m)), B.biUnion id = G.area X Y A ∧
      Set.PairwiseDisjoint (B : Set (Finset (Fin m))) id ∧
      (∀ U ∈ B, Forest.Step (∑ e ∈ U, G.edgeShift X Y e)) ∧
      ∀ K : G.Page, K.sites ∈ F → ∃ e ∈ K.val, ∃ f ∈ K.val,
        X e ≠ Y e ∧ X f = Y e ∧ Y f = X e ∧ ∀ U ∈ B, (e ∈ U ↔ f ∈ U) := by
  have guard := G.turn_guard inside use anti
  obtain ⟨B,hB,sep,small,together⟩ := guard.partition
  refine ⟨B,hB,sep,small,fun K hK => ?_⟩
  obtain ⟨x,y,z,eq,t⟩ := hit _ hK
  obtain ⟨a,b⟩ := anti _ _ _ t
  have xy : x ≠ y := by rintro rfl; simp [paint_irrefl] at a
  have xz : x ≠ z := by rintro rfl; simp [paint_irrefl] at b
  obtain ⟨e,he,ey⟩ := K.sites_link (by simp [eq]) (by simp [eq]) xy
  obtain ⟨f,hf,fz⟩ := K.sites_link (by simp [eq]) (by simp [eq]) xz
  have p : G.edgeTurns r x e f := ⟨y,z,ey,fz,t⟩
  obtain ⟨_,_,_,_,ce,cf,cg⟩ := guard.turn _ _ _ p
  exact ⟨e,he,f,hf,ce,cf,cg,together _ _ _ p⟩

end TriangleFree.Graph
