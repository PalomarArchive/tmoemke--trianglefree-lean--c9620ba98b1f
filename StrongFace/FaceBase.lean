-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace StrongFace

abbrev Z (m : ℕ) := Fin m → ℤ
abbrev R (m : ℕ) := Fin m → ℝ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℤ

variable {m : ℕ}

def val (w : R m) (x : Z m) : ℝ := ∑ i, w i * (x i : ℝ)
def supp {α : Type} [Zero α] (J : Finset (Fin m)) (p : Fin m → α) : Prop :=
  ∀ i, i ∉ J → p i = 0

def Binary (S : Set (Z m)) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ i, |(x-y) i| ≤ 1

def face (S : Set (Z m)) (p : Z m) : Set (Z m) :=
  {x | x ∈ S ∧ ∀ y ∈ S, p ⬝ᵥ y ≤ p ⬝ᵥ x}

def opt (S : Set (Z m)) (w : R m) : Set (Z m) :=
  {x | x ∈ S ∧ ∀ y ∈ S, val w y ≤ val w x}

def Correct (S : Set (Z m)) (O : Z m → Z m) : Prop := ∀ p, O p ∈ face S p

def Bdd (p : Z m) (B : ℤ) : Prop := ∀ i, |p i| ≤ B

end StrongFace
