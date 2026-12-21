-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBounds

/-!
# Integer linear forms in the original weights

Repricing uses only integer linear combinations, with a bound on the growth
of the coefficients for an arbitrary sequence of accepted pivot matrices.
-/

@[expose] public section

namespace StrongFace
open Finset

variable {m : ℕ}

def transform (M : Mat m) (I : Finset (Fin m)) (C : Mat m) : Mat m :=
  Matrix.of fun k j => M.det.sign * delta M I (fun i => C i j) k

private theorem val_linear (w : R m) (A : Mat m) (x : Z m) :
    val (fun i => val w (A i)) x = ∑ j, w j * ((x ⬝ᵥ (fun i => A i j) : ℤ) : ℝ) := by
  simp only [val, dotProduct, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem transform_val (w : R m) (M C : Mat m) (I : Finset (Fin m)) :
    (fun i => val w (transform M I C i)) = reprice M I (fun i => val w (C i)) := by
  funext k
  symm
  change _ = ∑ j, w j * (transform M I C k j : ℝ)
  simp only [reprice, transform, Matrix.of_apply, delta, Int.cast_mul, Int.cast_sum,
    val_linear, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem transform_bound {M C : Mat m} {U : ℤ} (I : Finset (Fin m))
    (hs : ∀ i j, |M i j| ≤ 1) (hU : 0 ≤ U) (hc : ∀ i j, |C i j| ≤ U) :
    ∀ i j, |transform M I C i j| ≤ (m : ℤ) * m.factorial * ((m:ℤ)*U) := by
  intro k j
  have hv : ∀ i ∈ I, |M i ⬝ᵥ (fun i => C i j)| ≤ (m : ℤ) * U := by
    intro i _
    rw [dotProduct_comm]
    exact abs_product_bound (fun t => hc t j) (hs i)
  have hg : |M.det.sign| ≤ 1 := by
    by_cases h : M.det = 0
    · simp [h]
    · exact (Int.abs_sign_of_ne_zero h).le
  rw [transform, Matrix.of_apply, abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hg)
  exact delta_bound hs (by positivity) hv k

end StrongFace
