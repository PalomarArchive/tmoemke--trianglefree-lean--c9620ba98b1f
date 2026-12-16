-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnSector
public import TriangleFree.ReadJoint

@[expose] public section

/-! A chart at a center has exactly the same through triangles as its
common record. Every seeded component has the same edge set and all
the same answers, including the signs on the external incidences. -/
namespace TriangleFree.Graph
open Visible Query Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M : Word m} {v u : Fin n} {i : Fin m}
    {x y z : Transcript n m} {A B U V : Finset (Fin n)}

namespace Completed
variable (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V)

include c ok hv

theorem adj_around {j : Fin n} (hj : j ∈ G.around M (reported x) v) (k : Fin n) :
    G.unionAdj M (reported x) j k ↔ G.unionAdj M (reported z) j k := by
  rw [unionAdj,unionAdj,G.reported_paint_stable j c.inside ok.coherent ok.legal
    (c.closed j (G.in_region hv hj)) k]

theorem through_eq :
    G.through M (reported x) v = G.through M (reported z) v := by
  ext A
  rw [mem_through,mem_through]
  constructor
  · rintro ⟨t,mem⟩
    exact ⟨(G.component_grows c.inside t).1,mem⟩
  rintro ⟨t,mem⟩
  refine ⟨⟨t.1,fun j hj k hk ne => ?_⟩,mem⟩
  have inside : j ∈ G.around M (reported x) v := by
    rw [← c.equal v hv]
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun h =>
      mem_union_left _ (G.mem_nearby.mpr (t.sub mem hj (Ne.symm h))))
  exact (c.adj_around ok hv inside k).mpr (t.sub hj hk ne)

variable (ha : A ∈ G.through M (reported x) v)
include ha

theorem reach_eq :
    Reach (G.unionAdj M (reported x)) A = Reach (G.unionAdj M (reported z)) A := by
  have sym (N : Word m) (a b) : G.unionAdj M N a b → G.unionAdj M N b a := by
    rw [unionAdj,unionAdj,G.paint_symm M a b,G.paint_symm N a b]
    exact id
  symm
  exact closed_reach (G.mem_through.mp ha).1
    (fun j hj => c.adj_around ok hv
      (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨A,ha,hj⟩)))) (sym _) (sym _)

theorem component_eq :
    component (G.unionAdj M (reported x)) A = component (G.unionAdj M (reported z)) A := by
  simp only [component,c.reach_eq ok hv ha]

theorem sector_eq :
    G.sector (G.unionAdj M (reported x)) A = G.sector (G.unionAdj M (reported z)) A := by
  apply filter_congr
  intro i _
  simp only [Link,c.reach_eq ok hv ha]

theorem excerpt_eq : G.excerpt M A x = G.excerpt M A z := by
  unfold excerpt
  rw [← c.component_eq ok hv ha]
  ext p
  simp only [mem_filter]
  refine ⟨fun h => ⟨c.inside h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  have mem : p.1 ∈ G.around M (reported x) v :=
    mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨A,ha,h.2⟩))
  rw [c.restriction]
  exact mem_filter.mpr ⟨h.1,by rw [c.whole]; exact G.in_region hv mem⟩

theorem view_eq : G.view M A x = G.view M A z :=
  Prod.ext (c.sector_eq ok hv ha) (c.excerpt_eq ok hv ha)

end Completed
end TriangleFree.Graph
