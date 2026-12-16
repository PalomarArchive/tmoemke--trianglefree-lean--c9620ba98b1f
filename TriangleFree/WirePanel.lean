-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadOutcome

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m k : ℕ}

/-- A local table keeps its own arity until the network is closed. -/
structure Cell where
  width : ℕ
  S : Finset (Word width)
  F : Word width → ℚ
  ex : Exchange S F

structure Panel (n : ℕ) where
  I : Type
  [finite : Fintype I]
  cell : I → Cell
  mate : (Σ i, Fin (cell i).width) → (Σ i, Fin (cell i).width)
  inv : Function.Involutive mate
  loc : ∀ i, Fin (cell i).width → Option (Fin n)
  free : ∀ i j v, loc i j = some v → mate ⟨i,j⟩ = ⟨i,j⟩

attribute [instance] Panel.finite

namespace Panel
variable (P : Panel n)
abbrev Pin := Σ i, Fin (P.cell i).width
abbrev State := ∀ i, Word (P.cell i).width

def Valid (X : P.State) : Prop :=
  (∀ i, X i ∈ (P.cell i).S) ∧
  ∀ p : P.Pin, X p.1 p.2 = X (P.mate p).1 (P.mate p).2

def load (X : P.State) (v : Fin n) : ℚ :=
  ∑ i, ∑ j, if P.loc i j = some v then bit (X i j) else 0

def score (X : P.State) : ℚ := ∑ i, (P.cell i).F (X i)

theorem load_nonneg (X : P.State) (v : Fin n) : 0 ≤ P.load X v := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  simp only [bit]
  split_ifs <;> norm_num

end Panel
end TriangleFree.Wiring
