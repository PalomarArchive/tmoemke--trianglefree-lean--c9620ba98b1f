-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Graph
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Gate tables over an ordered field. Values off the domain do not enter any comparison. -/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ}

abbrev Prices (K : Type*) (m : ℕ) := Fin m → K

def asScalar (b : Bool) : 𝕂 := if b then 1 else 0
def directionSign (X : Word m) (k : Fin m) : 𝕂 := if X k then -1 else 1
def pay (p : Prices 𝕂 m) (X : Word m) : 𝕂 := ∑ k, p k * asScalar (X k)

def flip (X : Word m) (i j : Fin m) : Word m :=
  fun k => if k = i ∨ k = j then !(X k) else X k

def ExchangeAt (S : Finset (Word m)) (F : Word m → 𝕂) (X Y : Word m) (i : Fin m) : Prop :=
  ∃ j, j ≠ i ∧ X j ≠ Y j ∧ flip X i j ∈ S ∧ flip Y i j ∈ S ∧
    F X + F Y ≤ F (flip X i j) + F (flip Y i j)

def Exchange (S : Finset (Word m)) (F : Word m → 𝕂) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, ∀ i, X i ≠ Y i → ExchangeAt S F X Y i

def EvenDomain (S : Finset (Word m)) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, Even (dist X Y)

def adjust (F : Word m → 𝕂) (p : Prices 𝕂 m) (X : Word m) := F X + pay p X

def MaxWord (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) : Prop :=
  X ∈ S ∧ ∀ Y ∈ S, F Y ≤ F X

def TwoMax (S : Finset (Word m)) (F : Word m → 𝕂) : Prop :=
  ∀ (p : Prices 𝕂 m) X Y, X ≠ Y → MaxWord S (adjust F p) X → MaxWord S (adjust F p) Y →
    (∀ Z, MaxWord S (adjust F p) Z → Z = X ∨ Z = Y) → dist X Y = 2

end TriangleFree
