-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadBase

@[expose] public section

/-! A queried vertex fixes its incident colors. Once the neighbors of the
center have been queried, all triangles through it are fixed. The same
argument along shared edges closes every component seeded by them. -/
namespace TriangleFree.Graph
open Visible Query Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

theorem around_eq_of_paint (M N N' : Word m) (v : Fin n)
    (agree : ∀ i ∈ G.around M N v, ∀ j, G.paint N i j = G.paint N' i j) :
    G.around M N' v = G.around M N v := by
  have adj (i) (hi : i ∈ G.around M N v) (j) :
      G.unionAdj M N i j ↔ G.unionAdj M N' i j := by
    rw [unionAdj,unionAdj,agree i hi j]
  have center := adj v (mem_insert_self ..)
  have near : G.nearby M N' v = G.nearby M N v := by
    ext j
    rw [mem_nearby,mem_nearby,center j]
  have inside {i} (hi : i = v ∨ G.unionAdj M N v i) : i ∈ G.around M N v :=
    mem_insert.mpr (hi.imp_right fun h => mem_union_left _ ((G.mem_nearby).mpr h))
  have seeds : G.through M N' v = G.through M N v := by
    ext A
    rw [mem_through,mem_through]
    constructor
    · rintro ⟨t,hv⟩
      refine ⟨⟨t.1,fun i hi j hj ne => ?_⟩,hv⟩
      have loc := inside (i := i) (or_iff_not_imp_left.mpr fun h =>
        (center i).mpr (t.sub hv hi (Ne.symm h)))
      exact (adj i loc j).mpr (t.sub hi hj ne)
    · rintro ⟨t,hv⟩
      refine ⟨⟨t.1,fun i hi j hj ne => ?_⟩,hv⟩
      have loc := inside (i := i) (or_iff_not_imp_left.mpr fun h => t.sub hv hi (Ne.symm h))
      exact (adj i loc j).mp (t.sub hi hj ne)
  have sym (U : Word m) (i j) : G.unionAdj M U i j → G.unionAdj M U j i := by
    rw [unionAdj,unionAdj,G.paint_symm M i j,G.paint_symm U i j]
    exact id
  have blocks : (G.through M N v).biUnion (component (G.unionAdj M N')) =
      (G.through M N v).biUnion (component (G.unionAdj M N)) := by
    apply biUnion_congr rfl
    intro A ha
    have same := closed_reach (U := G.unionAdj M N') (G.mem_through.mp ha).1
      (fun i hi => adj i (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨A,ha,hi⟩))))
      (sym N) (sym N')
    simp only [component,same]
  rw [around,around,near,seeds,blocks]

variable {s z : Finset (Fin n × Star m)}

theorem reported_paint_stable (v : Fin n) (sub : s ⊆ z) (coh : Coherent z)
    (ok : G.starOK z) (done : innerQuery s v) (j : Fin n) :
    G.paint (reported s) v j = G.paint (reported z) v j := by
  obtain ⟨a,ha⟩ := done
  apply Bool.eq_iff_iff.mpr
  simp only [paint,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,link⟩
    obtain ⟨w,b,hb,t⟩ := (reported_iff e).mp he
    exact ⟨e,(reported_iff e).mpr ⟨w,b,sub hb,t⟩,link⟩
  rintro ⟨e,he,link⟩
  obtain ⟨w,b,hb,t⟩ := (reported_iff e).mp he
  have inc : (G.edge e).1 = v ∨ (G.edge e).2 = v := by
    rcases link with h|h <;> simp [h]
  have agree := ok.1.consensus coh e hb (sub ha) (ok.1.incident w b hb e t) inc
  exact ⟨e,(reported_iff e).mpr ⟨v,a,ha,agree.mp t⟩,link⟩

theorem nearby_stable (M : Word m) (v : Fin n) (sub : s ⊆ z) (coh : Coherent z)
    (ok : G.starOK z) (done : innerQuery s v) :
    G.nearby M (reported z) v = G.nearby M (reported s) v := by
  ext j
  rw [mem_nearby,mem_nearby,unionAdj,unionAdj,G.reported_paint_stable v sub coh ok done j]

theorem around_stable (M : Word m) (v : Fin n) (sub : s ⊆ z) (coh : Coherent z)
    (ok : G.starOK z) (done : ∀ i ∈ G.around M (reported s) v, innerQuery s i) :
    G.around M (reported z) v = G.around M (reported s) v :=
  G.around_eq_of_paint _ _ _ _ fun i hi => G.reported_paint_stable i sub coh ok (done i hi)

end TriangleFree.Graph
