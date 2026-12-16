-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRule
public import TriangleFree.WireTriPay

@[expose] public section

namespace TriangleFree.Graph.TurnRule
open Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {T : Finset G.Page}
    {P Q : G.Page} {K : TurnKey n m} {i j : Fin m} {v : Fin n} {R : G.TurnRule M}

/-- A prescribed turn of opposite exclusive colors protects each
retained triangle visible in the component. -/
def Protects (R : G.TurnRule M) (T : Finset G.Page) : Prop :=
  ∀ P ∈ T, ∀ K : TurnKey n m, G.Feasible (reported K.2) → P.val ⊆ K.1 →
    (∀ i ∈ P.val, M i = true ∨ reported K.2 i = true) →
    ∃ i ∈ P.val, ∃ j ∈ P.val, M i = false ∧ reported K.2 i = true ∧
      M j = true ∧ reported K.2 j = false ∧ ∃ v, R.pair K v i j

theorem Protects.tags {E : Type} (h : R.Protects T) (hp : P ∈ T)
    (ok : G.Feasible (reported K.2)) (sub : P.val ⊆ K.1) (t : Fin m → E)
    (same : ∀ i ∈ P.val, ∀ j ∈ P.val, ∀ v, R.pair K v i j → t i = t j) :
    Wiring.TurnProtects P M (reported K.2) t := by
  intro vis
  obtain ⟨i,hi,j,hj,a,b,c,d,v,hv⟩ := h P hp K ok sub vis
  exact ⟨i,hi,j,hj,a,b,c,d,same i hi j hj v hv⟩

/-- The extra turns for books use only edges outside the retained pages. -/
def Outside (R : G.TurnRule M) (T : Finset G.Page) : Prop :=
  ∀ K v i j, R.pair K v i j → ∀ P ∈ T, i ∉ P.val

theorem page_meet (hi : i ∈ P.val) (hj : j ∈ P.val) :
    ∃ v, ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ ((G.edge j).1 = v ∨ (G.edge j).2 = v) := by
  obtain ⟨a,b,c,⟨ab,ac,bc⟩,eq⟩ := P.property
  simp only [eq,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact ⟨_,.inl rfl,.inl rfl⟩ | exact ⟨_,.inl rfl,.inl ab.symm⟩ |
      exact ⟨_,.inl rfl,.inl ab⟩ | exact ⟨_,.inr rfl,.inl ac.symm⟩ |
      exact ⟨_,.inl rfl,.inr ac⟩ | exact ⟨_,.inr rfl,.inr bc.symm⟩ |
      exact ⟨_,.inr rfl,.inr bc⟩

end TriangleFree.Graph.TurnRule
