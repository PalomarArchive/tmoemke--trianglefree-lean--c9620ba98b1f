-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldCheck
public import TriangleFree.SpanRoom
public import TriangleFree.RuleOrdinary
public import TriangleFree.TrackDirection

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Stage.Assembly.Copy
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}
    {J : P.BookGates T own a b} {Z : J.panel.State}
    {r : H.Page → Fin m} {c : β}
    {Q : H.StepRule ι M (P.removed T)} {e : ↥(P.treeEdges T)}

/-- In an ordinary visible book every turn can be kept. The same
track pays every allowed subset, including a selection of closed trails. -/
theorem ordinary (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 (M ∘ ι,c)) (px : P.pay (M ∘ ι,c) = P.opt 0)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (held : Q.Held R)
    (left : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)
    (live : tint (M ∘ ι) (reported x ∘ ι) e.val = true)
    (noRed : ∀ f K, ¬ P.RedSend T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) f e.val K)
    (ordinary : ¬ ((M ∘ ι) e.val = false ∧ (reported x ∘ ι) e.val = true ∧
      P.Dry T (M ∘ ι) e.val))
    (trace : J.Traces ι R Z x e (linkTrack R ι (J.endpoint ι R Z x e 1)
      (J.endpoint ι R Z x e (-1)) (fun _ _ _ => True) inj left ok)) :
    J.Playable ι R Q Z x e := by
  refine ⟨_,trace,?_⟩
  intro A _ _ _ _
  have w := J.located left ok ι R Z
  have side := w.held_at inj hm left ok (allow := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
  obtain ⟨cap,room⟩ := side.room inj same D l ev hm e.property left ok A
  have respect := w.ordinary_respects inj same hm left ok D l ev held
    (allow := fun _ _ _ => True) (fun _ _ _ => trivial) A
  refine ⟨?_,room⟩
  rw [HybridTest,ite_eq_left live]
  refine ⟨respect.1,fun _ => cap,fun f K send => (noRed f K send).elim,?_,fun _ _ => respect⟩
  intro f K send
  exact (ordinary ⟨send.2.2.2.2.2.1,send.2.2.2.2.2.2.1,D.blue_dry l ev hx px send⟩).elim

end TriangleFree.Forest.Model.BookGates
