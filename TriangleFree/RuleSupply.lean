-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleChoose

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d : Fin m} {M : Word k} {ι : Fin m → Fin k}

/-- The requests of a view are computed from the feasible word it
reports. Both edges must lie in the same component. -/
def Supplied (P : Model H β) (T : Finset (Fin n)) (M : Word k) (ι : Fin m → Fin k)
    (Q : H.StepRule ι M (P.removed T)) : Prop :=
  ∀ W : TurnKey n k, H.Feasible (reported W.2 ∘ ι) →
    ∃ J, P.BookTurns T (M ∘ ι) (reported W.2 ∘ ι)
        (P.wordChoice T (reported W.2 ∘ ι)) J ∧
      ∀ v i j, J v i j → ι i ∈ W.1 → ι j ∈ W.1 → Q.pair W v i j

theorem HubPlan.step_rule (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : H.Feasible (M ∘ ι)) : ∃ Q, P.Supplied T M ι Q := by
  let I := {W : TurnKey n k // H.Feasible (reported W.2 ∘ ι)}
  choose J acts pairs data using fun W : I =>
    R.book_turns l ev hm W.property (P.wordChoice T (reported W.val.2 ∘ ι))
  let Q : H.StepRule ι M (P.removed T) := {
    pair := fun W v i j => ∃ h : H.Feasible (reported W.2 ∘ ι),
      J ⟨W,h⟩ v i j ∧ ι i ∈ W.1 ∧ ι j ∈ W.1
    pairs := by
      intro W v
      constructor
      · rintro _ _ ⟨h,p,hi,hj⟩
        exact ⟨h,(pairs ⟨W,h⟩ v).swap p,hj,hi⟩
      · rintro _ _ ⟨h,p,_⟩
        exact (pairs ⟨W,h⟩ v).free p
      rintro _ _ _ ⟨h,p,_⟩ ⟨_,q,_⟩
      exact (pairs ⟨W,h⟩ v).unique p q
    valid := by
      rintro W v i j ⟨h,p,hi,_⟩
      have op := (acts ⟨W,h⟩).opp _ _ _ p
      exact ⟨hi,(data ⟨W,h⟩ _ _ _ p).1,op.1,op.2.1⟩
    uses := by
      rintro W v i j ⟨h,p,_⟩
      exact (data ⟨W,h⟩ _ _ _ p).2 }
  exact ⟨Q,fun W h => ⟨_,acts ⟨W,h⟩,fun _ _ _ p hi hj => ⟨h,p,hi,hj⟩⟩⟩

end TriangleFree.Forest.Model

namespace TriangleFree.Forest.Stage.Assembly
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M : Word m} {A B : Stage n} {r : ℕ}
    {rep : A.model.Replacement B.model} {ι : Fin A.edges → Fin m}
    {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}

def bookPolicy (n : ℕ) {m : ℕ} (M : Word m) : Policy n M :=
  fun A ι T Q => A.model.Supplied T M ι Q

theorem supply_books (G : Graph n m) (M : Word m) : Supply G M (bookPolicy n M) := by
  intro A ι _ _ hm S T a b d own R l ev
  exact R.step_rule l ev hm

/-- All cuts of the actual assembly keep their book prescriptions,
in addition to the retained triangles. No disjointness of vertices
between different cuts is required. -/
theorem prescribed {X : Word A.edges} (h : Assembly A B r rep X c D Z L)
    (p : BookPath A B r rep) (hm : A.graph.Feasible X) :
    ∃ R : A.graph.TurnRule X, R.Protects (B.model.T.image rep.page) ∧
      Marked (bookPolicy n X) R A B r rep id c D Z L :=
  h.marked p hm (supply_books A.graph X)

end TriangleFree.Forest.Stage.Assembly
