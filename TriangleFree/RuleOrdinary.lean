-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RulePass
public import TriangleFree.JointLocation

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Query TurnPath
open scoped Classical
variable {n m k : ℕ} {G : Graph n k} {H : Graph n m} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k} {ι : Fin m → Fin k}
    {R : G.TurnRule M} {x z : Transcript n k}
    {a b : Fin n} {d : Fin m} {own : Fin m → Fin n}
    {J : P.BookGates T own a b} {Z : J.panel.State} {e : ↥(P.treeEdges T)}
    {f g : Fin m → Fin (n+n)} {allow : Fin n → Fin m → Fin m → Prop}
    (w : Located R ι x (P.bookSites T (.inl e)) ∅ f g (P.envelope e.val)
      (J.location ι R Z x e))
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (ok : G.Admissible M z) (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
include w same hm plan l ev

/-- At ordinary books no physical turn on a visible page has to
be suppressed. Centered tips, leaf tips and hubs use the same tags. -/
theorem Located.ordinary (allowedPair : ∀ v i j, allow v i j) :
    P.Joined e.val ι R x (linkTrack R ι f g allow inj read ok).index := by
  have hl : (H.edge e.val).1 ∈ P.bookSites T (.inl e) := mem_insert_self ..
  have hr : (H.edge e.val).2 ∈ P.bookSites T (.inl e) :=
    mem_insert_of_mem (mem_singleton_self _)
  apply w.joined inj same hm read ok hl hr
  intro K hk he vis v i j hi hj ai aj op turn
  refine ⟨mem_envelope.mpr (.inr ⟨K,hk,he,hi⟩),
    mem_envelope.mpr (.inr ⟨K,hk,he,hj⟩),allowedPair _ _ _,allowedPair _ _ _,?_⟩
  by_cases hv : v ∈ T
  · exact J.location_page ι R Z x e plan l ev K hk he v i j hi hj ai aj hv
  have seen := chart_sites same hl hr he vis ∅ (ai.elim
    (fun h => h ▸ (K.sites_of_mem hi).1) (fun h => h ▸ (K.sites_of_mem hi).2))
  have act := (G.star_changed (read.coherence ok) read.legal (answer_mem (read.queried seen)) M
      (ι i)).mpr ⟨by rwa [← same],op.1⟩
  have rev := ((R.motion hm read ok seen false).1.turn _ act).2.2.1
  unfold trackAt at turn
  rw [turn] at rev
  exact J.location_outer ι R Z x e K hk he v i j hi hj ai aj hv turn rev

theorem Located.ordinary_respects {Q : H.StepRule ι M (P.removed T)} (held : Q.Held R)
    (allowedPair : ∀ v i j, allow v i j) (A : Finset (Fin m)) :
    P.Respects (M ∘ ι) (reported x ∘ ι) e.val
      (ChartTurn G (P.bookSites T (.inl e)) ∅ x Q)
      (blend (M ∘ ι) (reported x ∘ ι) (linkTrack R ι f g allow inj read ok).index A) :=
  (w.ordinary inj same hm read ok plan l ev allowedPair).respects same
    (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) held hm read ok A

end TriangleFree.Forest.Model.BookGates
