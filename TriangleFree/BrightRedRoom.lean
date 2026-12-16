-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightRoom
public import TriangleFree.SpanRoom

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b u v r : Fin n} {S T : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d h c : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {K : H.Page} {f g : Fin m → Fin (n+n)} {agree : TipTest n m}
    {Q : H.StepRule ι M (P.removed T)} {q : β}

theorem Located.red_room
    (w : Located R ι x (P.bookSites T (.inl e)) ∅ f g (P.envelope e.val) (J.location ι R Z x e))
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i)) (hm : G.Feasible M)
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (send : P.RedSend T (M ∘ ι) (reported x ∘ ι) agree h e.val K)
    (F : Frame K r u v c h e.val) (A : Finset (Fin m)) :
    let X := blend (M ∘ ι) (reported x ∘ ι)
      (linkTrack R ι f g (fun v _ _ => v ∉ T ∨ v = u) inj read ok).index A
    P.LocalRoom T e.val X ∧ P.Room T e.val X := by
  refine plan.envelope_room l ev e.property fun y hy => ?_
  rcases site_ends F.H (hy.imp Eq.symm Eq.symm) with rfl|rfl
  · apply plan.red_envelope l ev (feasible_pull inj same hm).1
      (feasible_pull inj same read.feasible).1 send F
    intro i hi
    unfold blend at hi
    split at hi
    · exact Bool.or_eq_true_iff.mpr (.inr hi)
    exact Bool.or_eq_true_iff.mpr (.inl hi)
  have held := w.held_side (allow := fun v _ _ => v ∉ T ∨ v = y) inj hm read ok hy
    (fun _ _ _ _ => Or.inr rfl)
  exact held.cap inj same hm read ok
    (mem_union_left _ (mem_union_left _ (mem_insert.mpr (hy.imp_right mem_singleton.mpr)))) A

end TriangleFree.Forest.Model.BookGates
