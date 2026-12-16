-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectBooks
public import TriangleFree.CollectToll
public import TriangleFree.BookReplacement

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}


theorem HubPlan.encoding (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange) :
    ∃ r, Nonempty (Tag.Encoding (P.books T own a b) r) :=
  P.books_encoding T own a b (fun _ he => R.realizes_piece l ev he)

end TriangleFree.Forest.Model

namespace TriangleFree.Forest.Stage
open scoped Classical
open Graph Finset
variable {n m : ℕ} {A B : Stage n}

theorem can_replace (n : ℕ) : CanReplace n := by
  intro A hv ready l ev overlap
  obtain ⟨S,T,a,b,d,own,R,_⟩ := hv.price_overlap ready overlap
  obtain ⟨k,H,edge,page,C⟩ := A.graph.cut (A.model.removed T)
  obtain ⟨r,et⟩ := R.encoding l ev
  exact ⟨k,H,A.model.residual page,A.model.w ∘ edge,_,inferInstance,A.model.books T own a b,
    r,et,R.replace l ev C,R.deletes l ev C⟩

/-- Record the actual books and cuts in order. This excludes arbitrary
replacements with the same optimal value and retains the data needed
to interpret original edge observations at every step. -/
inductive BookPath : (A B : Stage n) → ℕ → A.model.Replacement B.model → Prop
  | stop (A : Stage n) (hv : A.Valued) (ready : A.model.Ready) (sep : A.Separated) :
      BookPath A A 0 (.refl _)
  | more {A B : Stage n} {S T : Finset (Fin n)} {a b : Fin n} {d : Fin A.edges}
      {own : Fin A.edges → Fin n} {k r : ℕ} {H : Graph n k}
      {edge : Fin k → Fin A.edges} {page : H.Page → A.graph.Page}
      (hv : A.Valued) (ready : A.model.Ready) (R : A.model.HubPlan S T a b d own)
      (l : A.model.Laws) (ev : A.model.EvenExchange)
      (C : A.graph.Cut (A.model.removed T) H edge page)
      {rep : (A.model.afterBooks T own a b edge page).Replacement B.model}
      (tail : BookPath
        (A.add H (A.model.residual page) (A.model.w ∘ edge) (A.model.books T own a b)) B r rep) :
      BookPath A B (r + 1) ((R.replace l ev C).comp rep)

theorem BookPath.chain {r : ℕ} {rep : A.model.Replacement B.model} (p : BookPath A B r rep) :
    Chain Valued A B r ∧ B.Separated := by
  induction p with
  | stop _ hv _ sep => exact ⟨.stop hv,sep⟩
  | more hv _ R l ev C _ ih =>
    exact ⟨.more hv (R.replace l ev C) (R.deletes l ev C) ih.1,ih.2⟩

theorem books_finish {A : Stage n} (hv : A.Valued) (ready : A.model.Ready) :
    ∃ (B : Stage n) (r : ℕ) (rep : A.model.Replacement B.model), BookPath A B r rep := by
  classical
  by_cases sep : A.Separated
  · exact ⟨A,0,_,.stop A hv ready sep⟩
  obtain ⟨l,ev,_⟩ := hv.rules ready
  obtain ⟨S,T,a,b,d,own,R,_⟩ := hv.price_overlap ready sep
  obtain ⟨k,H,edge,page,C⟩ := A.graph.cut (A.model.removed T)
  obtain ⟨_,⟨et⟩⟩ := R.encoding l ev
  obtain ⟨B,r,rep,tail⟩ := books_finish
    (hv.add H (A.model.residual page) (A.model.w ∘ edge) et) ((R.replace l ev C).ready ready)
  exact ⟨B,r+1,_,.more hv ready R l ev C tail⟩
termination_by A.model.T.card
decreasing_by exact (R.exact l ev C).2

end TriangleFree.Forest.Stage
