-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnTrack

@[expose] public section

/-! A changed edge has a unique positive and a unique negative end.
Internal turns join these ends into paths and cycles. Crossing ends
are exactly the starts and finishes of paths. -/
namespace TriangleFree.Wiring.Track
open LocalTurn TurnPath Finset
variable {k r d : ℕ} (D : Track d k r) {i j : Fin k} {v : Fin d}

theorem stable (i j : Fin k) (h : D.step i j) : i ∈ D.C ∧ j ∈ D.C :=
  ⟨h.1,h.2.1⟩

theorem on_change (nz : D.z v (D.index i) ≠ 0) : D.X v (D.index i) ≠ D.Y v (D.index i) :=
  fun eq => nz ((D.good v).off _ eq)

theorem switched (ci : D.X v (D.index i) ≠ D.Y v (D.index i))
    (pair : D.turn v (D.index i) = D.index j) :
    D.X v (D.index j) ≠ D.Y v (D.index j) ∧ D.turn v (D.index j) = D.index i ∧
      D.z v (D.index j) = -D.z v (D.index i) := by
  obtain ⟨a,b,c,e⟩ := (D.good v).turn _ ci
  rw [← pair]
  exact ⟨by rw [a,b]; exact ci.symm,c,e⟩

theorem arrives (h : D.step i j) :
    ∃ v, D.z v (D.index j) = 1 ∧ D.turn v (D.index j) = D.index i := by
  obtain ⟨_,_,u,neg,p⟩ := h
  obtain ⟨_,inv,opp⟩ := D.switched (D.on_change (by rw [neg]; decide)) p
  exact ⟨u,by rw [opp,neg,neg_neg],inv⟩

theorem partial_step : Partial D.step := by
  constructor
  · intro i j k ij ik
    obtain ⟨hi,_,v,neg,p⟩ := ij
    obtain ⟨_,_,w,neg',q⟩ := ik
    have same := (D.neg i hi).unique neg neg'
    subst w
    exact D.inj (p.symm.trans q)
  intro i j k ji ki
  obtain ⟨v,pos,p⟩ := D.arrives ji
  obtain ⟨w,pos',q⟩ := D.arrives ki
  have same := (D.pos i ji.2.1).unique pos pos'
  subst w
  exact D.inj (p.symm.trans q)

theorem enter_iff (hi : i ∈ D.C) (pos : D.z v (D.index i) = 1) :
    D.index i ∈ D.leave v ↔ Start D.step i := by
  have ci : D.X v (D.index i) ≠ D.Y v (D.index i) := D.on_change (by rw [pos]; decide)
  constructor
  · intro out j h
    obtain ⟨u,hu,q⟩ := D.arrives h
    have eq := (D.pos i hi).unique pos hu
    subst u
    exact (mem_filter.mp out).2.2 (mem_image.mpr ⟨j,D.sub h.1,q.symm⟩)
  intro start
  refine mem_filter.mpr ⟨mem_image_of_mem _ (D.sub hi),ci,?_⟩
  intro inside
  obtain ⟨j,hj,p⟩ := mem_image.mp inside
  obtain ⟨cj,inv,opp⟩ := D.switched ci p.symm
  exact start j ⟨D.changes v j hj cj,hi,v,by rw [opp,pos],inv⟩

theorem exit_iff (hi : i ∈ D.C) (neg : D.z v (D.index i) = -1) :
    D.index i ∈ D.leave v ↔ Finish D.step i := by
  have ci : D.X v (D.index i) ≠ D.Y v (D.index i) := D.on_change (by rw [neg]; decide)
  constructor
  · rintro out j ⟨_,hj,u,hu,q⟩
    have eq := (D.neg i hi).unique neg hu
    subst u
    exact (mem_filter.mp out).2.2 (mem_image.mpr ⟨j,D.sub hj,q.symm⟩)
  intro finish
  refine mem_filter.mpr ⟨mem_image_of_mem _ (D.sub hi),ci,?_⟩
  intro inside
  obtain ⟨j,hj,p⟩ := mem_image.mp inside
  exact finish j ⟨hi,D.changes v j hj (D.switched ci p.symm).1,v,neg,p.symm⟩

theorem tag_pair (hi : i ∈ D.edges) (hj : j ∈ D.edges)
    (ci : D.X v (D.index i) ≠ D.Y v (D.index i)) (pair : D.turn v (D.index i) = D.index j) :
    tag D.step i = tag D.step j := by
  obtain ⟨cj,inv,opp⟩ := D.switched ci pair
  have a := D.changes v i hi ci
  have b := D.changes v j hj cj
  rcases (D.good v).active _ ci with pos|neg
  · exact (tag_step (S := D.step) (i := j) (j := i) ⟨b,a,v,by rw [opp,pos],inv⟩).symm
  exact tag_step (S := D.step) ⟨a,b,v,neg,pair⟩

end TriangleFree.Wiring.Track
