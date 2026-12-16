-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldMove
public import TriangleFree.BrightHybrid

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

/-- This check concerns a single book on one completed chart. There is
no term for a neighboring chart, an objective, a query law or a cut. -/
def Playable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Q : H.StepRule ι M (P.removed T)) (Z : J.panel.State) (x : Transcript n k)
    (e : ↥(P.treeEdges T)) : Prop :=
  ∃ B : BookTrack n m, J.Traces ι R Z x e B ∧
    ∀ A ⊆ B.labels, A.Nonempty → Set.InjOn B.src A → Set.InjOn B.dst A →
      let X := blend (M ∘ ι) (reported x ∘ ι) B.index A
      P.HybridTest T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x)
        (ChartTurn G (P.bookSites T (.inl e)) ∅ x Q) e.val X ∧ P.Room T e.val X

theorem Reads.tree_gate (read : J.Reads (M ∘ ι) Z) (D : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 (M ∘ ι,c)) (px : P.pay (M ∘ ι,c) = P.opt 0)
    (same : ∀ i, H.edge i = G.edge (ι i)) (inj : Function.Injective ι)
    (hm : G.Feasible M) (old : P.Allocates T (M ∘ ι) r)
    (supply : P.Supplied T M ι Q)
    (works : ∀ x z, G.Completed M (P.bookSites T (.inl e)) ∅ x z → G.Admissible M z →
      J.Playable ι R Q Z x e) :
    (J.routing ι R Z (P.bookMove T a b ι R r)).Gate G M (J.layout D l ev) ι Z (.inl e) := by
  refine .tree (fun _ => rfl) ?_
  intro x z left ok
  change G.Completed M (P.bookSites T (.inl e)) ∅ x z at left
  obtain ⟨B,trace,test⟩ := works x z left ok
  have turns := supply.report l inj same left ok
  rw [← P.wordChoice_chart T same M left.legal] at turns
  have price := D.hybrid_offer l ev hx px (feasible_pull inj same left.feasible) e
    (litPages_short P same left.screens.short _) turns (tipAgree ι R x)
  exact read.chart_receipt D l ev hx px same inj hm old left ok trace price test

end TriangleFree.Forest.Model.BookGates
