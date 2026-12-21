-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! The search contracts integer rows. We use the inverse change of coordinates
on strict witnesses only in the proof of termination. -/
namespace RationalLP.Strict
open Matrix

def scale (m N : ℕ) : ℕ := 8 * m * N
def cap (m N : ℕ) : ℕ := 2 * m * N * scale m N
def block (m N : ℕ) : ℕ := 64 * m^2 * N
def denom (m N : ℕ) : ℕ := block m N * (scale m N)^2
def rounds (m L : ℕ) : ℕ := 64*m^2*(m^2+(L+m^2+3)*m+1)

variable {m : ℕ}

def castRow (v : Fin m → ℤ) : Fin m → ℝ := fun i => (v i : ℝ)

def contract (N : ℕ) (v : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  (denom m N : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - vecMulVec v v

noncomputable def expand (N : ℕ) (v : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + ((denom m N : ℝ) - castRow v ⬝ᵥ castRow v)⁻¹ • vecMulVec (castRow v) (castRow v)

def budget (N : ℕ) (t : ℕ) (y : Fin m → ℤ) : Prop :=
  castRow y ⬝ᵥ castRow y ≤ (t : ℝ) * (2 * m * (scale m N : ℝ)^2)

def credit (N t : ℕ) (H : ℝ) (y : Fin m → ℤ) (z : Fin m → ℝ) : Prop :=
  ∀ j, |z j| ≤ H + 2 * (scale m N : ℝ) / denom m N *
    (z ⬝ᵥ castRow y + (t : ℝ) * (8 * m * H))

structure Rounded (N : ℕ) (u v : Fin m → ℤ) : Prop where
  bound : ∀ i, |v i| ≤ (scale m N : ℤ)
  peak : ∃ i, |v i| = (scale m N : ℤ)
  approx : ∃ c : ℝ, 0 < c ∧ ∀ i, |castRow v i - c * castRow u i| ≤ 1

def maxAbs (u : Fin m → ℤ) := (List.ofFn u).foldl (fun acc x => max acc x.natAbs) 0
def roundRow (N : ℕ) (u : Fin m → ℤ) : Fin m → ℤ :=
  fun i => (scale m N : ℤ) * u i / (maxAbs u : ℤ)

end RationalLP.Strict
