-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadSize
public import TriangleFree.ReadClosure

@[expose] public section

/-! Further answers preserve all neighbors and all vertices already
reachable in components of triangles through the center. -/
namespace TriangleFree.Graph
open Visible Query Finset
variable {n m : ℕ} (G : Graph n m)

theorem nearby_card {M N : Word m} (hm : G.Feasible M) (hn : G.Feasible N) (v : Fin n) :
    (G.nearby M N v).card ≤ 4 :=
  (union_card (G.paint_good hm) (G.paint_good hn) v _
    (fun _ hx => G.mem_nearby.mp hx)).2

theorem nearby_mono (M : Word m) (v : Fin n) {s z : Finset (Fin n × Star m)} (sub : s ⊆ z) :
    G.nearby M (reported s) v ⊆ G.nearby M (reported z) v := by
  intro x hx
  refine G.mem_nearby.mpr ((G.mem_nearby.mp hx).imp_right fun p => ?_)
  simp only [paint,decide_eq_true_eq] at p ⊢
  obtain ⟨i,hi,he⟩ := p
  obtain ⟨w,b,hw,g⟩ := (reported_iff i).mp hi
  exact ⟨i,(reported_iff i).mpr ⟨w,b,sub hw,g⟩,he⟩

theorem around_mono (M : Word m) (v : Fin n) {s z : Finset (Fin n × Star m)} (sub : s ⊆ z) :
    G.around M (reported s) v ⊆ G.around M (reported z) v := by
  intro x hx
  refine mem_insert.mpr ((mem_insert.mp hx).imp_right fun h => ?_)
  refine mem_union.mpr ((mem_union.mp h).imp (fun a => G.nearby_mono M v sub a) fun b => ?_)
  obtain ⟨A,ha,xa⟩ := mem_biUnion.mp b
  obtain ⟨tri,va⟩ := G.mem_through.mp ha
  obtain ⟨larger,keep⟩ := G.component_grows sub tri
  exact mem_biUnion.mpr ⟨A,G.mem_through.mpr ⟨larger,va⟩,keep xa⟩

end TriangleFree.Graph
