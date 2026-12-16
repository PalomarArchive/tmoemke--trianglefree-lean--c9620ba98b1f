-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkChainStep
public import TriangleFree.WireAssembly

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M : Word m} {A B : Stage n} {r : ℕ}
    {rep : A.model.Replacement B.model} {ι : Fin A.edges → Fin m}
    {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}

/-- A condition on a single choice of step rule. It can prescribe
simultaneous behavior for an entire family of keys. -/
abbrev Policy (n : ℕ) {m : ℕ} (M : Word m) :=
  ∀ (A : Stage n) (ι : Fin A.edges → Fin m) (T : Finset (Fin n)),
    A.graph.StepRule ι M (A.model.removed T) → Prop

def Supply (G : Graph n m) (M : Word m) (φ : Policy n M) : Prop :=
  ∀ (A : Stage n) (ι : Fin A.edges → Fin m), Function.Injective ι →
    (∀ i, A.graph.edge i = G.edge (ι i)) → A.graph.Feasible (M ∘ ι) →
    ∀ {S T : Finset (Fin n)} {a b : Fin n} {d : Fin A.edges} {own : Fin A.edges → Fin n},
    A.model.HubPlan S T a b d own → A.model.Laws → A.model.EvenExchange →
      ∃ Q, φ A ι T Q

/-- A certificate for the exact panel and reference used for routing.
The *same* original rule keeps the chosen pairs at every removed book.
The embedding in the recursive clause is composition with the actual cut. -/
inductive Marked (φ : Policy n M) (W : G.TurnRule M) :
    (A B : Stage n) → ℕ → A.model.Replacement B.model →
    (Fin A.edges → Fin m) → A.choices →
    (D : Panel n) → D.State → D.Layout A.graph A.model.w → Prop
  | stop (A : Stage n) (ι : Fin A.edges → Fin m) (c : A.choices)
      (hx : A.model.Valid 0 (M ∘ ι,c)) (px : A.model.pay (M ∘ ι,c) = A.model.opt 0)
      (sep : A.Separated)
      (Z : (separated A.graph A.model.T A.model.w).State)
      (read : Tile.Represents (separatedTile A.graph A.model.T A.model.w) (M ∘ ι) Z) :
      Marked φ W A A 0 (.refl _) ι c (separated A.graph A.model.T A.model.w) Z
        (Panel.Layout.last _ _ _ sep)
  | more {A B : Stage n} {S T : Finset (Fin n)} {a b : Fin n} {d : Fin A.edges}
      {own : Fin A.edges → Fin n} {k r : ℕ} {H : Graph n k}
      {edge : Fin k → Fin A.edges} {page : H.Page → A.graph.Page}
      (R : A.model.HubPlan S T a b d own) (l : A.model.Laws) (ev : A.model.EvenExchange)
      (C : A.graph.Cut (A.model.removed T) H edge page)
      {rep : (A.model.afterBooks T own a b edge page).Replacement B.model}
      {ι : Fin A.edges → Fin m} {c : A.choices}
      (hx : A.model.Valid 0 (M ∘ ι,c)) (px : A.model.pay (M ∘ ι,c) = A.model.opt 0)
      (J : A.model.BookGates T own a b) {U : J.panel.State} (read : J.Reads (M ∘ ι) U)
      {y : {Y // A.model.Legal T Y}} (fit : J.Fits y.val U)
      {D : Panel n} {Z : D.State}
      {L : D.Layout H (A.model.w ∘ edge)}
      (Q : A.graph.StepRule ι M (A.model.removed T))
      (satisfies : φ A ι T Q) (held : Q.Held W)
      (tail : Marked φ W
        (A.add H (A.model.residual page) (A.model.w ∘ edge) (A.model.books T own a b)) B r rep
        (ι ∘ edge) (c,y) D Z L) :
      Marked φ W A B (r+1) ((R.replace l ev C).comp rep) ι c
        (J.panel.join D) (J.panel.pair D U Z)
        (Panel.Layout.prepend (w := A.model.w) C (J.layout R l ev) L)

end TriangleFree.Forest.Stage.Assembly
