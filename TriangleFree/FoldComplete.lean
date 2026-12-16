-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldOrdinary
public import TriangleFree.RulePlayable
public import TriangleFree.BrightPlayable
public import TriangleFree.DarkPlayable
public import TriangleFree.SpanDry

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k}
    {x z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}
    {J : P.BookGates T own a b} {Z : J.panel.State} {c : β}
    {Q : H.StepRule ι M (P.removed T)} {e : ↥(P.treeEdges T)}

/-- There are five cases. A chord carrying compensation to an absent
edge is impossible. A blue receiver is dry. The ordinary case retains
all physical pairs, including the prescribed ones on visible pages. -/
theorem playable (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 (M ∘ ι,c)) (px : P.pay (M ∘ ι,c) = P.opt 0)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (held : Q.Held R)
    (left : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z) :
    J.Playable ι R Q Z x e := by
  by_cases live : tint (M ∘ ι) (reported x ∘ ι) e.val = true
  · by_cases red : ∃ f K, P.RedSend T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) f e.val K
    · obtain ⟨_,_,send⟩ := red
      exact playable_red D l ev hx px inj same hm left ok send
    by_cases dry : (M ∘ ι) e.val = false ∧ (reported x ∘ ι) e.val = true ∧ P.Dry T (M ∘ ι) e.val
    · exact playable_blue D l ev inj same hm left ok dry.1 dry.2.1 dry.2.2
    exact ordinary D l ev hx px inj same hm held left ok live
      (fun f K h => red ⟨f,K,h⟩) dry
      (J.traces_link same D l ev left ok R Z inj hm (fun _ _ _ => True) (fun _ _ _ _ => trivial))
  have miss : (M ∘ ι) e.val = false ∧ (reported x ∘ ι) e.val = false := by
    simpa [tint] using live
  by_cases dry : P.Dry T (M ∘ ι) e.val
  · exact playable_dark_dry D l ev inj same hm left ok miss.1 miss.2 dry
  exact J.playable_dark_wet R Q Z D l ev inj same hm left ok miss.1 miss.2 dry

end TriangleFree.Forest.Model.BookGates

namespace TriangleFree.Forest.Stage.Assembly
open Graph Finset Wiring
variable {n m : ℕ} {G : Graph n m} {M : Word m}

theorem books_checked (hm : G.Feasible M) (W : G.TurnRule M) : StepCheck W := by
  intro A ι inj same S T a b d own plan l ev c hx px J U read Q supply held
  exact read.step plan l ev hx px inj same hm supply
    (fun _ _ _ left ok => Model.BookGates.playable plan l ev hx px inj same hm held left ok)

end TriangleFree.Forest.Stage.Assembly
