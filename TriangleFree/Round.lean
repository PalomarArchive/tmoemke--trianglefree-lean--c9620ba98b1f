-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Layout

@[expose] public section

namespace TriangleFree.Search.Layout.Round
open scoped Classical
noncomputable section

variable {P : Type*} [Fintype P] {L : Layout P} {k : ℕ} (T : L.Round k)

def off (z : P ⊕ P) : Prop := ∀ i, z ≠ T.C.left i ∧ z ≠ T.C.right i

def away (p : P) := T.off (.inl p)

def untouched : Finset (Finset P) := L.groups.filter fun g => ∀ i, T.visit i ≠ some g

def groupPart (i : Fin k) : Finset P :=
  match T.visit i with
  | none => Finset.univ.filter fun p => T.C.left i = .inl p
  | some g => g.filter T.away

def fresh : Finset P := Finset.univ.biUnion T.groupPart

def wire (p : P) := if T.away p then L.wire p else p

def amounts (y : P → ℤ) (i : Fin k) := ∑ p ∈ T.groupPart i, y p

/-- Conditions for balance in the new system, stated before packaging the layout. -/
def After (y : P → ℤ) :=
  (∀ p, y p = y (T.wire p)) ∧ (∀ g ∈ T.untouched, ∑ p ∈ g, y p = 0) ∧
  ∑ p ∈ T.fresh, y p = 0

def Lifted (x y : P → ℤ) :=
  (∀ p, T.away p → x p = y p) ∧
  ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q →
    Even (x p - x q - y p) ∧ y q = 0

end
end TriangleFree.Search.Layout.Round
