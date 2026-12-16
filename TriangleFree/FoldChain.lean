-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldInstall
public import TriangleFree.RuleSupply

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly
open Graph Finset Wiring BookPath
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M : Word m} {A B : Stage n} {r : ℕ}
    {rep : A.model.Replacement B.model} {ι : Fin A.edges → Fin m}
    {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {W : G.TurnRule M}

/-- A single step only uses the frame at this stage, its own old
optimum and the requests held by the original turn rule. -/
def StepCheck (W : G.TurnRule M) : Prop :=
  ∀ (A : Stage n) (ι : Fin A.edges → Fin m), Function.Injective ι →
    (∀ i, A.graph.edge i = G.edge (ι i)) →
    ∀ {S T : Finset (Fin n)} {a b : Fin n} {d : Fin A.edges} {own : Fin A.edges → Fin n},
    ∀ (R : A.model.HubPlan S T a b d own) (l : A.model.Laws) (ev : A.model.EvenExchange)
      (c : A.choices), A.model.Valid 0 (M ∘ ι,c) → A.model.pay (M ∘ ι,c) = A.model.opt 0 →
    ∀ (J : A.model.BookGates T own a b) (U : J.panel.State), J.Reads (M ∘ ι) U →
    ∀ Q : A.graph.StepRule ι M (A.model.removed T), A.model.Supplied T M ι Q → Q.Held W →
      ∃ b : Copy.Books J.panel m,
        b.Part W (J.layout R l ev) ι U (A.model.removed T) (fun _ => True)

/-- Use the very same gates, reference words and cut injections at
every step. The proof does not choose an assembly afresh for a reader. -/
theorem Marked.fold (h : Marked (bookPolicy n M) W A B r rep ι c D Z L)
    (inj : Function.Injective ι) (same : ∀ i, A.graph.edge i = G.edge (ι i))
    (step : StepCheck W) :
    ∃ (Y : (terminal B).State) (F : Copy A B rep D Z L Y) (b : Copy.Books D m),
      Tile.Represents (separatedTile B.graph B.model.T B.model.w) ((M ∘ ι) ∘ rep.edge) Y ∧
      b.Part W L ι Z (univ.image rep.edge)ᶜ (fun i => i ∉ Set.range F.gate) := by
  induction h with
  | stop A ι c hx px sep Z read =>
    let F : Copy A A (.refl _) (terminal A) Z (Panel.Layout.last _ _ _ sep) Z :=
      ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
        fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    let b : Copy.Books (terminal A) m := ⟨Sigma.fst,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
    have inside (i : (terminal A).I) : i ∈ Set.range F.gate := ⟨i,rfl⟩
    refine ⟨Z,F,b,read,⟨fun q h => (h (inside q.1)).elim,fun q h => (h (inside q.1)).elim⟩,
      fun _ _ _ _ _ _ _ _ => (neg_zero : -(0 : ℚ) = 0).symm,fun _ _ _ => rfl,?_,
      fun i h => (h (inside i)).elim⟩
    constructor
    · intro _ _ _ _ _ q _ h
      exact (h (inside q.1)).elim
    · intro _ _ _ _ _
      simp [b,Model.Replacement.refl]
    intro _ _ _ _ _
    simp [b,Model.Replacement.refl]
  | @more A B S T a b d own k r H edge page R l ev C rep ι c hx px J U read y fit D Z L Q good held tail ih =>
    obtain ⟨b₀,left⟩ := step A ι inj same R l ev c hx px J U read Q good held
    obtain ⟨Y,F,b₁,ref,right⟩ :=
      ih (inj.comp C.inj) (fun i => (C.same i).trans (same _))
    let copy : Copy A B ((R.replace l ev C).comp rep) (J.panel.join D) (J.panel.pair D U Z)
        (Panel.Layout.prepend (w := A.model.w) C (J.layout R l ev) L) Y :=
      ⟨fun i => Sum.inr (F.gate i),Sum.inr_injective.comp F.inj,
        F.cell,F.state,F.loc,F.empty,F.sites,fun i => by
          change Function.extend edge (L.coeff (F.gate i)) (fun _ => 0) = _
          rw [F.coeff]
          exact Separation.coeff_extend B.model.T i rep.edge edge A.model.w C.inj⟩
    refine ⟨Y,copy,b₀.join b₁,ref,?_⟩
    apply (left.prepend C right).finish
    · rintro (i|i)
      · exact iff_of_true trivial (by rintro ⟨j,hj⟩; cases hj)
      exact not_congr ⟨fun ⟨j,hj⟩ => ⟨j,congrArg Sum.inr hj⟩,
        fun ⟨j,hj⟩ => ⟨j,Sum.inr.inj hj⟩⟩
    change ((univ.image rep.edge).image (edge : Fin k → Fin A.edges))ᶜ = _
    exact congrArg (fun s : Finset (Fin A.edges) => sᶜ) (Finset.image_image (s := univ) (f := rep.edge) (g := edge))


end TriangleFree.Forest.Stage.Assembly
