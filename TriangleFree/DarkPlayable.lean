-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkReceiverTrack
public import TriangleFree.JointRed

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Stage.Assembly.Copy
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b : Fin n} {own : Fin m → Fin n} {d f : Fin m}
    {J : P.BookGates T own a b} {Z : J.panel.State}
    {K : H.Page} {c : β}
    {Q : H.StepRule ι M (P.removed T)} {e : ↥(P.treeEdges T)}

/-- A red receiver exposes its marked end and retains every turn
at the other hub. The transferred chord stays selected whenever the
base is removed in an admissible selection of trails. -/
theorem playable_red
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 (M ∘ ι,c)) (px : P.pay (M ∘ ι,c) = P.opt 0)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i)) (hm : G.Feasible M)
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)
    (send : P.RedSend T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) f e.val K) :
    J.Playable ι R Q Z x e := by
  obtain ⟨w,u,v,F,_⟩ := send.chord l
  refine playable_red_of_separation plan l ev hx px inj same hm read ok send F ?_
  intro _ A src dst
  exact (J.located read ok ι R Z).red_separation inj same read ok l (A := A) src dst send F

end TriangleFree.Forest.Model.BookGates
