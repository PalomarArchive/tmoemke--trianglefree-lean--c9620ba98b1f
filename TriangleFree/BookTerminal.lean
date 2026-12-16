-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookReduction
public import TriangleFree.ReferenceCase
public import TriangleFree.ScenarioOutcome

@[expose] public section

namespace TriangleFree.Forest.Stage
open scoped Classical
open Graph Finset
variable {n m : ℕ} {A B : Stage n}

theorem BookPath.coordinates {r : ℕ} {rep : A.model.Replacement B.model} (p : BookPath A B r rep) :
    Function.Injective rep.edge ∧ (∀ i, B.graph.edge i = A.graph.edge (rep.edge i)) ∧
    B.model.w = A.model.w ∘ rep.edge ∧ Function.Injective rep.page ∧
    (∀ L, (rep.page L).val = L.val.image rep.edge) ∧ (∀ L, L ∈ B.model.T ↔ rep.page L ∈ A.model.T) := by
  induction p with
  | stop _ _ _ _ => exact ⟨Function.injective_id,fun _ => rfl,rfl,Function.injective_id,
      fun L => by simp [Model.Replacement.refl],fun _ => Iff.rfl⟩
  | @more A B S T a b d own k r H edge page _ _ R l ev C rep _ ih =>
    obtain ⟨inj,same,w,distinct,edges,mem⟩ := ih
    refine ⟨C.inj.comp inj,fun i => (same i).trans (C.same _),w,C.distinct.comp distinct,?_,?_⟩
    · intro L
      change (page (rep.page L)).val = L.val.image (edge ∘ rep.edge)
      exact (C.edges _).trans ((congrArg (Finset.image edge) (edges L)).trans image_image)
    intro L
    exact (mem L).trans (A.model.residual_mem page _)

theorem BookPath.descend {r : ℕ} {rep : A.model.Replacement B.model} (p : BookPath A B r rep)
    (ready : A.model.Ready) :
    B.model.T.card + r ≤ A.model.T.card ∧ B.Separated ∧ B.Valued ∧ B.model.Ready ∧
      B.model.Laws ∧ B.model.EvenExchange ∧ B.model.opt 0 = A.model.opt 0 := by
  obtain ⟨chain,sep⟩ := p.chain
  obtain ⟨val,hb⟩ := chain.invariant ready
  obtain ⟨laws,ex,_⟩ := val.rules hb
  exact ⟨chain.length,sep,val,hb,laws,ex,rep.optimal⟩

end TriangleFree.Forest.Stage

namespace TriangleFree.Graph
open Forest Finset
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}

/-- All choices of the reduction are made before the law and even
before the degree profile. The same restriction works for all ties. -/
theorem Critical.book_terminal (h : G.Critical k M w) :
    ∃ (T : Finset G.Page) (B : Stage n) (r : ℕ)
      (rep : (Model.mk (vacuous n) T w).Replacement B.model),
      T.Nonempty ∧ (Model.mk (vacuous n) T w).Ready ∧ G.PricedForest M w T ∧
      Stage.BookPath (Stage.atGraph G w T) B r rep ∧
      B.model.T.card + r ≤ T.card ∧ B.Separated ∧ B.Valued ∧ B.model.Ready ∧
      B.model.Laws ∧ B.model.EvenExchange ∧ B.model.opt 0 = value w M ∧
      (∀ L ∈ B.model.T, (Model.mk (vacuous n) T w).gain (rep.page L) ≤ B.model.gain L) ∧
      ∀ X ∈ ties G.family M w, ∃ y, B.model.Valid 0 y ∧
        B.model.pay y = value w M ∧ y.1 = X ∘ rep.edge := by
  obtain ⟨T,ne,ready,eq,valid⟩ := h.pages
  obtain ⟨B,r,rep,p⟩ := Stage.books_finish (Stage.initial G w T) ready
  obtain ⟨bound,sep,hv,hb,l,ev,opt⟩ := p.descend ready
  refine ⟨T,B,r,rep,ne,ready,G.forest_of_ready ready eq valid,p,bound,sep,hv,hb,l,ev,
    opt.trans eq,fun _ hl => rep.gain_le hl,?_⟩
  intro X hx
  have pay : (Model.mk (vacuous n) T w).pay (X,()) = (Model.mk (vacuous n) T w).opt 0 := by
    change value w X + 0 = _
    rw [add_zero,eq]
    exact ((mem_ties _ _ _ _).mp hx).2
  obtain ⟨y,hy,py,he⟩ := rep.preserve (valid X hx) (fun _ => le_rfl) pay
  exact ⟨y,hy,py.trans (opt.trans eq),he⟩

end TriangleFree.Graph
