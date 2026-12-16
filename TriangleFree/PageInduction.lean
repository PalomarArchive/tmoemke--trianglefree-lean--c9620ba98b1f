-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageCompose

@[expose] public section

/-! Terminating reduction to edge-disjoint prohibitions, conditional on
a local replacement at every stage with a shared edge. The predicate I
may require additional data on the accumulated occupancy valuation. -/
namespace TriangleFree.Forest
open Graph
variable {n m : ℕ}

structure Stage (n : ℕ) where
  edges : ℕ
  graph : Graph n edges
  choices : Type
  [finite : Fintype choices]
  model : Model graph choices

attribute [instance] Stage.finite

namespace Stage
variable {A B C : Stage n} {I : Stage n → Prop}

def atGraph (G : Graph n m) (w : Vec m) (T : Finset G.Page) : Stage n where
  edges := m
  graph := G
  choices := Unit
  model := ⟨vacuous n,T,w⟩

def Separated (A : Stage n) : Prop :=
  ∀ K ∈ A.model.T, ∀ L ∈ A.model.T, K ≠ L → Disjoint K.val L.val

theorem overlap (h : ¬A.Separated) :
    ∃ K ∈ A.model.T, ∃ L ∈ A.model.T, K ≠ L ∧ ∃ e ∈ K.val, e ∈ L.val := by
  unfold Separated at h
  push Not at h
  obtain ⟨K,hk,L,hl,ne,hd⟩ := h
  exact ⟨_,hk,_,hl,ne,Finset.not_disjoint_iff.mp hd⟩

/-- Only one proper replacement needs to be found in each nonterminal
case. The extra invariant is preserved through the whole chain. -/
def Progress (I : Stage n → Prop) : Prop :=
  ∀ A, I A → A.model.Ready → ¬A.Separated →
    ∃ B : Stage n, I B ∧ ∃ step : A.model.Replacement B.model, step.Deletes

inductive Chain (I : Stage n → Prop) : Stage n → Stage n → ℕ → Prop
  | stop {A : Stage n} : I A → Chain I A A 0
  | more {A B C : Stage n} {k : ℕ} (a : I A) (step : A.model.Replacement B.model)
      (strict : step.Deletes) (tail : Chain I B C k) : Chain I A C (k + 1)

theorem Chain.length {k : ℕ} (p : Chain I A B k) :
    B.model.T.card + k ≤ A.model.T.card := by
  induction p with
  | stop => simp
  | more _ _ strict _ ih =>
    have := Model.Replacement.descends strict
    omega

theorem Chain.compose {k : ℕ} (p : Chain I A B k) :
    Nonempty (A.model.Replacement B.model) := by
  induction p with
  | stop => exact ⟨.refl _⟩
  | more _ step _ _ ih =>
    obtain ⟨rest⟩ := ih
    exact ⟨step.comp rest⟩

theorem Chain.invariant {k : ℕ} (p : Chain I A B k) (h : A.model.Ready) :
    I B ∧ B.model.Ready := by
  induction p with
  | stop a => exact ⟨a,h⟩
  | more _ step _ _ ih => exact ih (step.ready h)

theorem reduce (step : Progress I) {A : Stage n} (initial : I A) (h : A.model.Ready) :
    ∃ B k, Chain I A B k ∧ B.Separated := by
  classical
  by_cases done : A.Separated
  · exact ⟨A,0,.stop initial,done⟩
  obtain ⟨B,hb,s,strict⟩ := step A initial h done
  obtain ⟨C,k,p,hc⟩ := reduce step hb (s.ready h)
  exact ⟨C,k+1,.more initial s strict p,hc⟩
termination_by A.model.T.card
decreasing_by exact Model.Replacement.descends strict

/-- The reduction starts at the actual graph with the covered supporting
objective. It returns a single final model preserving every original tie
and all individual surviving page gains as lower bounds. -/
theorem reduce_graph {G : Graph n m} {M : Word m} {w : Vec m}
    (hw : Best G.family w M) (hc : G.Covered M w)
    (start : ∀ T, (atGraph G w T).model.Ready → I (atGraph G w T))
    (step : Progress I) :
    ∃ (T : Finset G.Page) (B : Stage n) (k : ℕ), Chain I (atGraph G w T) B k ∧
      B.model.T.card + k ≤ T.card ∧ B.Separated ∧ I B ∧ B.model.Ready ∧
      B.model.opt 0 = value w M ∧
      ∃ rep : (Model.mk (vacuous n) T w).Replacement B.model,
        (∀ L ∈ B.model.T, (Model.mk (vacuous n) T w).gain (rep.page L) ≤ B.model.gain L) ∧
        ∀ X ∈ ties G.family M w, ∃ y, B.model.Valid 0 y ∧
          B.model.pay y = value w M ∧ y.1 = X ∘ rep.edge := by
  obtain ⟨T,ready,eq,ties⟩ := Model.ready_graph hw hc
  obtain ⟨B,k,p,sep⟩ := reduce step (start T ready) ready
  obtain ⟨inv,hb⟩ := p.invariant ready
  obtain ⟨rep⟩ := p.compose
  have opt := rep.optimal.trans eq
  refine ⟨T,B,k,p,p.length,sep,inv,hb,opt,rep,fun _ hl => rep.gain_le hl,?_⟩
  intro X hx
  have pay : (Model.mk (vacuous n) T w).pay (X,()) = (Model.mk (vacuous n) T w).opt 0 := by
    change value w X + 0 = _
    rw [add_zero,eq]
    exact (mem_ties _ _ _ _).mp hx |>.2
  obtain ⟨y,hy,py,he⟩ := rep.preserve (ties X hx) (fun _ => le_rfl) pay
  exact ⟨y,hy,py.trans opt,he⟩

end Stage
end TriangleFree.Forest
