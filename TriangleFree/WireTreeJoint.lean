-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeReassign
public import TriangleFree.ShiftFacesBase
public import TriangleFree.ReadPlan
public import TriangleFree.ReadJoint

@[expose] public section

/-! A book chart and any containing admissible record agree on chord
selection. If selected, the chord reveals all three local neighborhoods
of that page, even when the page itself is invisible. The graph of this
stage may use different edge numbers from the original graph. -/
namespace TriangleFree.Graph
open Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k}
    {M : Word k} {x z : Transcript n k} {U V : Finset (Fin n)}
    {edge : Fin m → Fin k} {e j : Fin m} {K : H.Page}

theorem Page.third (he : e ∈ K.val) (hj : j ∈ K.val) (ne : j ≠ e)
    (hu : (H.edge e).1 ∈ U) (hv : (H.edge e).2 ∈ U) :
    ∃ i w, w ∈ U ∧ H.Links j w i ∧ K.sites ⊆ insert i U := by
  obtain ⟨i,f,g,F,L,eq⟩ := (H.links_edge e).spokes K he
  have sub : K.sites ⊆ insert i U := by
    intro v h
    obtain ⟨p,hp,hv'⟩ := mem_biUnion.mp h
    simp only [eq,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · simp only [mem_insert,mem_singleton] at hv'
      exact mem_insert_of_mem (hv'.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv))
    · rcases F with h|h <;> simp only [h,mem_insert,mem_singleton] at hv' <;>
        rcases hv' with rfl|rfl <;> simp [hu]
    · rcases L with h|h <;> simp only [h,mem_insert,mem_singleton] at hv' <;>
        rcases hv' with rfl|rfl <;> simp [hv]
  simp only [eq,mem_insert,mem_singleton] at hj
  rcases hj with h|rfl|rfl
  · exact (ne h).elim
  · exact ⟨i,_,hu,F,sub⟩
  exact ⟨i,_,hv,L,sub⟩

theorem Completed.page_edge (same : ∀ i, H.edge i = G.edge (edge i))
    (ok : G.Admissible M z) (read : G.Completed M U V x z)
    (he : e ∈ K.val) (hj : j ∈ K.val) (ne : j ≠ e)
    (hu : (H.edge e).1 ∈ U) (hv : (H.edge e).2 ∈ U) :
    reported x (edge j) = reported z (edge j) ∧
      (reported x (edge j) = true → K.sites ⊆ G.centers M (reported x) U V) := by
  obtain ⟨i,w,hw,h,sub⟩ := Page.third he hj ne hu hv
  have link : G.Links (edge j) w i := by
    unfold Links at h ⊢
    rwa [← same]
  have centers : U ⊆ G.centers M (reported x) U V :=
    fun _ hi => mem_union_left _ (mem_union_left _ hi)
  have done := read.closed w (G.in_region (centers hw) (mem_insert_self ..))
  constructor
  · simpa only [link.paint] using G.reported_paint_stable w read.inside ok.coherent ok.legal done i
  intro sel
  apply sub.trans
  rw [insert_subset_iff]
  refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨w,hw,G.mem_nearby.mpr (.inr ?_)⟩),centers⟩
  rwa [link.paint]

end TriangleFree.Graph
