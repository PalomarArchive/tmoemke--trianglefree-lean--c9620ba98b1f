-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.SearchRecover
public import TriangleFree.DigitsReply
public import TriangleFree.Factor

@[expose] public section

/-!
The maximum of the normalized direction LP is attained at a normalized
difference of two binary words. Its distance lies between one and the
dimension, so the scale computed from the weights clears every possible
denominator. The sum of absolute weights bounds every objective gap.
-/
namespace BitMatch
open TriangleFree

variable {m : ℕ}

theorem bonusWeights_eq {n : ℕ} (G : Graph n m) (w : Vec m) :
    bonusWeights (List.ofFn w) = List.ofFn (G.factorWeights w) := by
  simp only [bonusWeights, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  congr 1
  funext i
  exact (G.factorWeights_apply w i).symm

theorem gridScale_ofFn (w : Vec m) :
    gridScale (List.ofFn w) = m.factorial * commonDen w := by
  simp only [gridScale, List.length_ofFn, List.map_ofFn, List.prod_ofFn, commonDen,
    Function.comp_def]

/-- The nonnegative part of any optimal value lies on our grid. -/
theorem grid_bound {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop}
    {w : Vec m} {v : ℚ} {ask : Finset (Fin m) → Bool}
    (exactK : Exact S M K) (reply : Correct M K w (some (v, ask))) :
    ∃ z : ℕ, max 0 v * gridScale (List.ofFn w) = (z : ℚ) ∧ z ≤ gridLimit (List.ofFn w) := by
  rcases le_total v 0 with hv | hv
  · exact ⟨0, by simp [hv], Nat.zero_le _⟩
  rw [max_eq_right hv]
  obtain ⟨N, _, hne, hval⟩ := reply_gap exactK reply
  obtain ⟨a, ha⟩ := (scaled_gap w N M).1
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.cast_pos.mp (dist_pos hne)) (dist_le_dim M N)
  let ws := List.ofFn w
  have hz : v * gridScale ws = ((a * k : ℤ) : ℚ) := by
    dsimp only [ws]
    rw [gridScale_ofFn, hk, Nat.cast_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      ← ha, ← hval]
    ring
  have eq : v * gridScale ws = ((a * k : ℤ).natAbs : ℚ) := by
    symm
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← hz, abs_of_nonneg (by positivity)]
  refine ⟨_, eq, ?_⟩
  rw [gridLimit, Int.floor_toNat]
  apply Nat.le_floor
  rw [← eq]
  apply mul_le_mul_of_nonneg_right _ (gridScale_pos ws).le
  have hd : (1 : ℚ) ≤ TriangleFree.dist M N := by
    exact_mod_cast (show 1 ≤ TriangleFree.dist M N from Nat.cast_pos.mp (dist_pos hne))
  rw [List.map_ofFn, List.sum_ofFn]
  exact (le_mul_of_one_le_right hv hd).trans (hval.le.trans (Graph.value_gap_le w N M))

end BitMatch
