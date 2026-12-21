-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankCore
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A block of updates at least doubles the determinant. With the chosen
number of rounds the entry bound from the perturbed witnesses forbids
this much growth, even allowing the factorial in the Leibniz formula. -/
namespace RationalLP.Strict
open Matrix

theorem rounds_pos {m : ℕ} (hm : 0 < m) (L : ℕ) : 0 < rounds m L := by
  unfold rounds
  positivity

private theorem factorial_le_two (m : ℕ) : (m.factorial : ℝ) ≤ (2 : ℝ)^(m^2) := by
  have h : m.factorial ≤ (2 : ℕ)^(m^2) := by
    rw [sq m,pow_mul]
    exact (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
  exact_mod_cast h

private theorem entry_le_two (m L : ℕ) :
    4 * ((2 : ℝ)^L * (m.factorial : ℝ) + 1) ≤ (2 : ℝ)^(L+m^2+3) := by
  have h : (2 : ℝ)^L * (m.factorial : ℝ) ≤ (2 : ℝ)^(L+m^2) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (factorial_le_two m) (by positivity)
  have h1 : (1 : ℝ) ≤ (2 : ℝ)^(L+m^2) := one_le_pow₀ (by norm_num)
  rw [pow_add _ _ 3]
  linarith

private theorem one_block {B : ℕ} (hb : 0 < B) :
    (2 : ℝ) ≤ (1 + 1 / (B : ℝ))^B := by
  have hp : (0 : ℝ) < B := by exact_mod_cast hb
  have h : (-2 : ℝ) ≤ 1 / (B : ℝ) := by
    exact (by norm_num : (-2 : ℝ) ≤ 0).trans (by positivity)
  have t := one_add_mul_le_pow h B
  rw [one_div,mul_inv_cancel₀ hp.ne'] at t
  rw [one_div]
  exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans t

theorem limit_det {m L : ℕ} (hm : 0 < m) (U : Matrix (Fin m) (Fin m) ℝ)
    (bd : ∀ i j, |U i j| ≤ 4 * (((2:ℝ)^L) * (m.factorial : ℝ) + 1)) :
    U.det < (1 + 1 / (block m (rounds m L) : ℝ)) ^ ((rounds m L)^2) := by
  let e := m^2 + (L+m^2+3)*m
  let B := block m (rounds m L)
  have hb : 0 < B := by
    have := rounds_pos hm L
    unfold B block
    positivity
  have eq : (rounds m L)^2 = B*(e+1) := by
    unfold B block rounds e
    ring
  have hu : |U.det| ≤ (m.factorial : ℝ) * ((2:ℝ)^(L+m^2+3))^m := by
    have hx (i j) : |U i j| ≤ (2:ℝ)^(L+m^2+3) := (bd i j).trans (entry_le_two m L)
    simpa only [Fintype.card_fin,nsmul_eq_mul] using!
      Matrix.det_le (A := U) (abv := AbsoluteValue.abs) hx
  calc
    _ ≤ |U.det| := le_abs_self _
    _ ≤ (2:ℝ)^e := by
      unfold e
      rw [pow_add,pow_mul _ (L+m^2+3)]
      exact hu.trans (mul_le_mul_of_nonneg_right (factorial_le_two m) (by positivity))
    _ < (2:ℝ)^(e+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by
      rw [eq,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (one_block hb) _

end RationalLP.Strict
