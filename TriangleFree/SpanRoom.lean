-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanCapacity
public import TriangleFree.DarkChoice

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring BookGates
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T S : Finset (Fin n)} {M : Word k} {X : Word m}
    {x z : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {a b u v : Fin n} {d e i j : Fin m} {own : Fin m → Fin n}
    {R : G.TurnRule M} {E : Type} {t : Fin m → E}

theorem CapAt.fans (cap : P.CapAt e X u)
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (link : H.Links e u v) :
    (P.fan T X e u).card ≤ 2 ∧
    ∀ i ∈ P.envelope e, ∀ w, H.Links i u w → w ∈ T → X i = true →
      (P.fan T X e u).card ≤ 1 := by
  let A := (P.envelope e).filter (fun i => AtSite H i u ∧ X i = true)
  let F := (P.fan T X e u).image (spokeId e u)
  have size : F.card = (P.fan T X e u).card :=
    card_image_of_injOn fun _ hk _ hl eq => (plan.spoke_inj l ev he he hk hl eq).2.2
  have sub : F ⊆ A := by
    intro i hi
    obtain ⟨K,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨_,_,_,_,_,_,L,sel⟩ := mem_fan.mp hk
    refine mem_filter.mpr ⟨spoke_envelope (mem_bookSpokes.mpr ⟨u,v,link,K,hk,rfl⟩),?_⟩
    rw [L.spoke_id]
    exact ⟨at_link L.H.symm,sel⟩
  rw [← size]
  refine ⟨(card_le_card sub).trans cap,?_⟩
  intro i hi w hw tw on
  have mem : i ∈ A := mem_filter.mpr ⟨hi,at_link hw,on⟩
  have miss : i ∉ F := by
    intro h
    obtain ⟨K,hk,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,out,_,_,_,L,_⟩ := mem_fan.mp hk
    rw [L.spoke_id] at hw
    exact out ((hw.right_eq L.H.symm) ▸ tw)
  have num : (insert i F).card ≤ 2 := (card_le_card (insert_subset_iff.mpr ⟨mem,sub⟩)).trans cap
  rw [card_insert_of_notMem miss] at num
  omega

theorem HubPlan.envelope_room (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (bound : ∀ u, trackHub H e u → P.CapAt e X u) :
    P.LocalRoom T e X ∧ P.Room T e X := by
  have side {u v} (h : H.Links e u v) := (bound u ((at_link h).imp Eq.symm Eq.symm)).fans
    plan l ev he h
  have caps : P.LocalRoom T e X := by
    intro K hk hit i hi u v w link conn hw sel
    exact (side link).2 i (mem_envelope.mpr (.inr ⟨K,hk,hit,hi⟩)) w conn hw sel
  have add {u v} (h : H.Links e u v) : (P.fan T X e u).card + (X e).toNat ≤ 2 := by
    cases on : X e
    · exact (side h).1
    have tv := ((link_treeEdges h (mem_treeEdges.mp he).1).mp he).2
    exact Nat.add_le_add_right ((side h).2 e (mem_insert_self ..) v h tv on) 1
  refine ⟨caps,add (H.links_edge e),add (H.links_edge e).symm,?_⟩
  intro pos
  obtain ⟨K,hk⟩ := card_pos.mp pos
  obtain ⟨ch,ek⟩ := mem_routed.mp hk
  obtain ⟨w,u,v,f,F,hf⟩ := chord_frame_at l ch he ek
  have sel := (P.chordOf_spec l ch).2
  have small := caps K (mem_chords.mp ch).1 ek _ F.mem v w u F.F.symm F.E.symm
    (F.inside he hf).2.1 sel
  rcases F.F with eq|eq <;> simp only [eq] <;> tauto

theorem HeldAt.room [DecidableEq E] (h : P.HeldAt e ι R x t)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : G.Feasible M) (he : e ∈ P.treeEdges T)
    (read : G.Completed M (P.bookSites T (.inl ⟨e,he⟩)) ∅ x z) (ok : G.Admissible M z)
    (A : Finset E) :
    let Y := blend (M ∘ ι) (reported x ∘ ι) t A
    P.LocalRoom T e Y ∧ P.Room T e Y := by
  refine plan.envelope_room l ev he fun u hu => ?_
  have held : P.HeldSide e ι R x t u := h u hu
  exact held.cap inj same hm read ok
    (mem_union_left _ (mem_union_left _ (mem_insert.mpr (hu.imp_right mem_singleton.mpr)))) A

end TriangleFree.Forest.Model
