-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireLayout
public import TriangleFree.WireSepLabels

@[expose] public section

namespace TriangleFree.Forest.Stage
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {X : Word A.edges} {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}

/-- The actual wired decomposition, retaining the local references,
the cut injections and the selected book tables at each step. The old
occupancy is outside the panel. Every new occupancy is inside it. -/
inductive Assembly : (A B : Stage n) → ℕ → A.model.Replacement B.model →
    Word A.edges → A.choices → (D : Panel n) → D.State → D.Layout A.graph A.model.w → Prop
  | stop (A : Stage n) (X : Word A.edges) (c : A.choices)
      (hx : A.model.Valid 0 (X,c)) (px : A.model.pay (X,c) = A.model.opt 0)
      (sep : A.Separated)
      (Z : (separated A.graph A.model.T A.model.w).State)
      (read : Tile.Represents (separatedTile A.graph A.model.T A.model.w) X Z) :
      Assembly A A 0 (.refl _) X c (separated A.graph A.model.T A.model.w) Z
        (Panel.Layout.last _ _ _ sep)
  | more {A B : Stage n} {S T : Finset (Fin n)} {a b : Fin n} {d : Fin A.edges}
      {own : Fin A.edges → Fin n} {k r : ℕ} {H : Graph n k}
      {edge : Fin k → Fin A.edges} {page : H.Page → A.graph.Page}
      (R : A.model.HubPlan S T a b d own) (l : A.model.Laws) (ev : A.model.EvenExchange)
      (C : A.graph.Cut (A.model.removed T) H edge page)
      {rep : (A.model.afterBooks T own a b edge page).Replacement B.model}
      {X : Word A.edges} {c : A.choices}
      (hx : A.model.Valid 0 (X,c)) (px : A.model.pay (X,c) = A.model.opt 0)
      (J : A.model.BookGates T own a b) {U : J.panel.State} (read : J.Reads X U)
      {y : {Y // A.model.Legal T Y}} (fit : J.Fits y.val U)
      {D : Panel n} {Z : D.State}
      {L : D.Layout H (A.model.w ∘ edge)}
      (tail : Assembly
        (A.add H (A.model.residual page) (A.model.w ∘ edge) (A.model.books T own a b)) B r rep
        (X ∘ edge) (c,y) D Z L) :
      Assembly A B (r+1) ((R.replace l ev C).comp rep) X c
        (J.panel.join D) (J.panel.pair D U Z)
        (Panel.Layout.prepend (w := A.model.w) C (J.layout R l ev) L)

theorem BookPath.assemble (p : BookPath A B r rep)
    (hx : A.model.Valid 0 (X,c)) (px : A.model.pay (X,c) = A.model.opt 0) :
    ∃ (D : Panel n) (Z : D.State) (L : D.Layout A.graph A.model.w), Assembly A B r rep X c D Z L := by
  induction p with
  | stop A _ _ sep =>
    obtain ⟨Z,h⟩ := Tile.read_all (separatedTile A.graph A.model.T A.model.w)
      ((Separation.avoids_iff _ _).mp hx.1)
    exact ⟨_,Z,_,.stop A X c hx px sep Z h⟩
  | @more A B S T a b d own k r H edge page _ _ R l ev C rep _ ih =>
    obtain ⟨J⟩ := R.make_gates l ev
    obtain ⟨U,read⟩ := J.read R l ev (Model.optimal_cap hx) (Model.optimal_avoid hx T)
    obtain ⟨_,y,fit,hy,py⟩ := read.advance R l ev C hx px
    obtain ⟨D,Z,L,tail⟩ := ih hy py
    exact ⟨_,_,_,.more R l ev C hx px J read fit tail⟩

theorem Assembly.reference (h : Assembly A B r rep X c D Z L) :
    D.Valid Z ∧ (∀ i, D.load Z i = A.graph.degree X i) ∧ D.score Z = value A.model.w X := by
  induction h with
  | stop A _ _ _ _ sep _ read =>
    exact ⟨read.admissible,read.load_eq (Separation.partition _ sep),
      read.score_eq (Separation.partition _ sep)⟩
  | @more A B S T a b d own k r H edge page R l ev C rep X c hx px J U read y fit D Z L _ ih =>
    refine ⟨(J.panel.pair_valid D U Z).mpr ⟨read.valid,ih.1⟩,?_,?_⟩
    · intro i
      rw [J.panel.pair_load,ih.2.1]
      exact read.cut_load C i
    rw [J.panel.pair_score,ih.2.2,(read.advance R l ev C hx px).1,C.value,add_comm]
    rfl

end TriangleFree.Forest.Stage
