-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookTheorem
public import TriangleFree.BranchStage

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}

/-- One price system simultaneously bounds every unshifted list of
arguments, every parity-compatible set of book bits and every exterior
assignment. The list is allowed to be empty. -/
def BookBound (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (d : Fin m) : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (A : Finset ι) (f h : ι → Fin n)
    (orig : ι → Option (Fin m)) (g : ι → ℚ) (pages : Fin m → Finset G.Page),
    P.BookInput T own a b d A f h orig g pages →
    ∀ x, P.Valid (demand T f A) x → Blank (P.removed T) x.1 →
    ∀ p : Fin m → Bool, (∀ v, Even ((∑ i ∈ A, if h i = v then 1 else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (p e).toNat)) →
    P.pay x + (∑ i ∈ A, g i) + (∑ v ∈ T, P.assigned T own v) -
      (∑ i ∈ A, P.assigned T own (h i) / 2) +
      (∑ e ∈ P.treeEdges T, bit (p e) * (P.budget a b e / 2 -
        ∑ K ∈ pages e, P.pagePrice a b K)) ≤ P.opt 0

theorem HubPlan.bound (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange) :
    P.BookBound T own a b d := by
  intro ι _ A f h orig g pages D x
  exact D.upper R l ev

end TriangleFree.Forest.Model

namespace TriangleFree.Forest.Stage
variable {n : ℕ} {A : Stage n}

theorem Valued.book_bound (h : A.Valued) (ready : A.model.Ready) (overlap : ¬ A.Separated) :
    ∃ S T a b d own, A.model.HubPlan S T a b d own ∧ A.model.BookBound T own a b d := by
  obtain ⟨l,ev,_⟩ := h.rules ready
  obtain ⟨S,T,a,b,d,own,R,_⟩ := h.price_overlap ready overlap
  exact ⟨S,T,a,b,d,own,R,R.bound l ev⟩

end TriangleFree.Forest.Stage

namespace TriangleFree.Graph
open Forest Finset
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m} {T : Finset G.Page}

theorem PricedForest.book_bound (h : G.PricedForest M w T) :
    let P := Model.mk (vacuous n) T w
    ∀ e, P.Shared e → ∃ U V a b d own, e ∈ P.treeEdges U ∧
      P.HubPlan U V a b d own ∧ P.BookBound V own a b d := by
  intro P e sh
  have l : P.Laws := h.2.2.2.1
  obtain ⟨U,V,a,b,d,own,R,he⟩ := sh.plan l
  exact ⟨U,V,a,b,d,own,he,R,R.bound l (G.initial_exchange T w).2.2⟩

end TriangleFree.Graph
