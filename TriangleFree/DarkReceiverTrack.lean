-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkReceiver
public import TriangleFree.BrightRedRoom
public import TriangleFree.TrackReady
public import TriangleFree.FoldPlayable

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

theorem playable_red_of_separation
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 (M ∘ ι,c)) (px : P.pay (M ∘ ι,c) = P.opt 0)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i)) (hm : G.Feasible M)
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)
    (send : P.RedSend T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) f e.val K)
    {w u v : Fin n} {j : Fin m} (F : Frame K w u v j f e.val)
    (apart :
      let B := linkTrack R ι (J.endpoint ι R Z x e 1) (J.endpoint ι R Z x e (-1))
        (fun v _ _ => v ∉ T ∨ v = u) inj read ok
      ∀ A : Finset (Fin m), Set.InjOn B.src A → Set.InjOn B.dst A →
        let X := blend (M ∘ ι) (reported x ∘ ι) B.index A
        X e.val = false → X (P.chordOf T K) = true) :
    J.Playable ι R Q Z x e := by
  let allow : TipTest n m := fun v _ _ => v ∉ T ∨ v = u
  have trace := J.traces_link same plan l ev read ok R Z inj hm allow (fun _ hv _ _ => .inl hv)
  refine ⟨_,trace,?_⟩
  intro A _ _ src dst
  have loc := J.located read ok ι R Z
  obtain ⟨cap,room⟩ := loc.red_room inj same hm read ok plan l ev send F A
  refine ⟨plan.red_test l ev hx px send ?_ cap (apart A src dst),room⟩
  intro i
  unfold blend
  split <;> simp

end TriangleFree.Forest.Model.BookGates
