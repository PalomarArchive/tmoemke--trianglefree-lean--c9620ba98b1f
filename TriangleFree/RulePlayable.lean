-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleWetJoin
public import TriangleFree.TrackReady

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring
open scoped Classical
variable {n m k : ℕ} {G : Graph n k} {H : Graph n m} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k} {ι : Fin m → Fin k}
    {x z : Transcript n k} {a b : Fin n} {d : Fin m} {own : Fin m → Fin n}
    {e : ↥(P.treeEdges T)} (J : P.BookGates T own a b) (R : G.TurnRule M)
    (Q : H.StepRule ι M (P.removed T)) (Z : J.panel.State)

/-- A missing nondry book is playable on every completed chart.
Its two possible compensations are both determined before the trail
labels are tested. All subcollections, including closed trails, pass. -/
theorem playable_dark_wet (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i)) (hm : G.Feasible M)
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)
    (miss : (M ∘ ι) e.val = false) (off : (reported x ∘ ι) e.val = false)
    (wet : ¬P.Dry T (M ∘ ι) e.val) : J.Playable ι R Q Z x e := by
  refine ⟨J.wetTrack ι R Z inj read ok,?_,?_⟩
  · exact J.traces_of_endpoints same plan l ev read ok R Z rfl rfl
      (J.wet_tips R Z inj same hm read ok)
  exact fun A _ _ _ _ => J.wet_tests R Z inj same hm read ok plan l ev miss off wet Q A

end TriangleFree.Forest.Model.BookGates
