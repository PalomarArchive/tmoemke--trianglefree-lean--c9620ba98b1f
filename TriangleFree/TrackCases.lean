-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackDirection

@[expose] public section

/-! Classification in the original stage. Each non-base envelope edge is
seen at exactly one of the two hubs. At its other endpoint it is a leaf
spoke, an auxiliary tree partner, or an active chord. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T U V : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {D : BookTrack n m}

variable {i u w : Fin n} {j : Fin m}
    (same : ∀ i, H.edge i = G.edge (ι i)) (plan : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange)
    (c : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)


theorem classify_edge (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (mem : j ∈ P.envelope e.val) (notBase : j ≠ e.val) :
    ∃ i u w, H.Links e.val i u ∧ H.Links j i w ∧ w ≠ u ∧
      ((w ∉ T ∧ j ∈ P.bookSpokes T (fun _ => true) e.val) ∨
       (w ∈ T ∧ j ∈ P.treeEdges T) ∨
       (w ∈ T ∧ j ∉ P.treeEdges T ∧ (P.routed T (Graph.single j) e.val).Nonempty)) := by
  obtain ⟨K,hk,he,hj⟩ := (mem_envelope.mp mem).resolve_left notBase
  obtain ⟨w,p,q,hp,hq,eq⟩ := (H.links_edge e.val).spokes K he
  have F : Frame K w (H.edge e.val).1 (H.edge e.val).2 e.val q p :=
    ⟨H.links_edge e.val,hq.symm,hp.symm,by rw [eq,pair_comm p q]⟩
  have frame : ∃ i u f, Frame K w i u e.val f j := by
    simp only [eq,mem_insert,mem_singleton] at hj
    rcases hj with h|rfl|rfl
    · exact (notBase h).elim
    · exact ⟨_,_,_,F⟩
    exact ⟨_,_,_,F.flip⟩
  obtain ⟨i,u,f,A⟩ := frame
  refine ⟨i,u,w,A.E,A.H.symm,A.F.ne,?_⟩
  rcases plan.classify l ev A hk e.property with ⟨out,_⟩|⟨hf,notTree⟩|⟨tree,_⟩
  · exact .inl ⟨out,mem_bookSpokes.mpr
      ⟨i,u,A.E,K,A.fan_iff.mpr ⟨hk,out,rfl⟩,A.spoke_id.symm⟩⟩
  · have hw := ((link_treeEdges A.F (mem_treeEdges.mp hf).1).mp hf).1
    have ch : K ∈ P.chords T (Graph.single j) := by
      exact mem_chords.mpr ⟨hk,_,_,_,_,_,_,A.turn,e.property,hf,by simp [Graph.single]⟩
    exact .inr (.inr ⟨hw,notTree,K,mem_routed.mpr ⟨ch,he⟩⟩)
  exact .inr (.inl ⟨((link_treeEdges A.H (mem_treeEdges.mp tree).1).mp tree).1,tree⟩)

theorem location_other (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n k)
    (base : H.Links e.val i u) (edge : H.Links j i w) (ne : w ≠ u) (inside : w ∈ T) :
    J.location ι R Z x e w j = if j ∈ P.treeEdges T then firstPort i else firstPort u := by
  have off : ¬AtSite H j u := fun h =>
    (site_ends edge h).elim base.ne.symm ne.symm
  have hit := at_link edge
  have away : ¬trackHub H e.val w := by
    rcases base with h|h <;> simp [trackHub,h,ne,edge.ne.symm]
  rw [location,ite_eq_left inside,ite_eq_right away]
  rcases base with h|h <;> by_cases ht : j ∈ P.treeEdges T <;> simp [h,hit,off,ht]

theorem unused_hub (l : P.Laws) (e : ↥(P.treeEdges T)) (R : G.TurnRule M)
    (off : j ∉ P.envelope e.val ∨ (j ∈ P.treeEdges T ∧ j ≠ e.val)) :
    P.hubTerm T ι R x e.val v j = 0 := by
  have diff : e.val ≠ j := by
    intro eq
    rcases off with h|h
    · exact h (mem_envelope.mpr (.inl eq.symm))
    exact h.2 eq.symm
  have nofan : P.fan T (Graph.single j) e.val v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    have f := P.spoke_removed e.property hk
    have eq : spokeId e.val v K = j := by simpa [Graph.single] using f.2.1
    rcases off with h|h
    · obtain ⟨ht,_,_,_,_,_,F,_⟩ := mem_fan.mp hk
      exact h (mem_envelope.mpr (.inr ⟨K,ht,F.mem,eq ▸ (F.spoke_id.symm ▸ F.turn.mem)⟩))
    exact f.2.2 (eq.symm ▸ h.1)
  have noChord : P.routed T (Graph.single j) e.val = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    obtain ⟨h,he⟩ := mem_routed.mp hk
    obtain ⟨atK,on⟩ := P.chordOf_spec l h
    have eq : P.chordOf T K = j := by simpa [Graph.single] using on
    rcases off with h'|h'
    · exact h' (mem_envelope.mpr (.inr ⟨K,(mem_chords.mp h).1,he,eq ▸ atK.mem⟩))
    exact atK.not_tree l (eq.symm ▸ h'.1)
  simp [hubTerm,nofan,noChord,Graph.single,diff]

include same c ok in
theorem tipTerm_zero (J : P.BookGates T own a b) (R : G.TurnRule M) (Z : J.panel.State)
    (out : v ∉ T)
    (off : ¬(j ∈ P.envelope e.val ∧ AtSite H j v ∧ M (ι j) ≠ reported x (ι j))) (b : Fin 2) :
    J.tipTerm ι R Z x e v b j = 0 := by
  rw [tipTerm]
  split
  · rename_i h
    have eq : G.slots (G.double M) false v (trackAt ι j) =
        starSlots (answer x v) false (trackAt ι j) := by
      by_cases seen : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅
      · by_contra ne
        obtain ⟨hit,diff⟩ := (G.star_changed (c.coherence ok) c.legal
          (answer_mem (c.queried seen)) M (ι j)).mp ne
        exact off ⟨spoke_envelope h,by rwa [← same] at hit,diff⟩
      exact J.tipSlot_off same e out (Subset.refl x) c.legal seen _ (mem_image_of_mem _ h)
    simp [LocalTurn.selected,eq]
  rfl

end TriangleFree.Forest.Model.BookGates
