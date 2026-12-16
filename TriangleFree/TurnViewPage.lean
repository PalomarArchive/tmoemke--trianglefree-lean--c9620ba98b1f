-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnViewKeys
public import TriangleFree.TurnRule
public import TriangleFree.ShiftRegions
public import TriangleFree.Deletion

@[expose] public section

/-! A visible prescribed page uses one common view at every endpoint.
Visibility, edge colors and feasibility can all be tested on that view. -/
namespace TriangleFree.Graph
open Visible Query Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M : Word m} {v u : Fin n} {i : Fin m}
    {x y z : Transcript n m} {A B U V : Finset (Fin n)}

variable (G) {K : TurnKey n m}

theorem page_view (P : G.Page) (vis : ∀ i ∈ P.val, M i = true ∨ reported x i = true) :
    ∃ K : TurnKey n m, P.val ⊆ K.1 ∧ ∀ i ∈ P.val,
      K ∈ G.views M x (G.edge i).1 ∧ K ∈ G.views M x (G.edge i).2 := by
  refine ⟨G.view M P.sites x,P.in_area vis,fun i hi => ?_⟩
  have t := P.sites_tri vis
  obtain ⟨a,b⟩ := P.sites_of_mem hi
  exact ⟨mem_image.mpr ⟨P.sites,G.mem_through.mpr ⟨t,a⟩,rfl⟩,
    mem_image.mpr ⟨P.sites,G.mem_through.mpr ⟨t,b⟩,rfl⟩⟩

theorem view_feasible (hx : G.Feasible (reported x)) (hK : K ∈ G.views M x v) :
    G.Feasible (reported K.2) := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp hK
  refine G.feasible_downward hx fun i hi => ?_
  obtain ⟨u,b,hb,j⟩ := (reported_iff i).mp hi
  exact (reported_iff i).mpr ⟨u,b,(mem_filter.mp hb).1,j⟩

theorem view_report (ok : G.starOK x) (hK : K ∈ G.views M x v) (hi : i ∈ K.1) :
    reported K.2 i = reported x i := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp hK
  obtain ⟨_,B,h,hu,hv⟩ := (mem_filter.mp hi).2
  rw [Bool.eq_iff_iff,reported_iff,reported_iff]
  constructor
  · rintro ⟨u,b,hb,j⟩
    exact ⟨u,b,(mem_filter.mp hb).1,j⟩
  rintro ⟨u,b,hb,j⟩
  refine ⟨u,b,mem_filter.mpr ⟨hb,?_⟩,j⟩
  change u ∈ component (G.unionAdj M (reported x)) A
  exact h.sub ((ok.1.incident u b hb i j).elim (fun eq => eq ▸ hu) (fun eq => eq ▸ hv))

end TriangleFree.Graph
