-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexStars

@[expose] public section

/-! Uniform polynomial bounds on the tables and the full dense matrix. -/
namespace TriangleFree.Graph

theorem indexedDim_poly (n m k : ℕ) :
    indexedDim n m k ≤ 26244^k * (n+m+1)^(5*k) := by
  refine (indexedDim_bound n m k).trans ?_
  rw [pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ (n+1) * ((m+1)^4 * 4 * 3^8) := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left (by apply Nat.succ_le_of_lt; positivity) _
    _ ≤ (n+m+1) * ((n+m+1)^4 * 4 * 3^8) := by
      exact Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
    _ = _ := by ring

theorem indexedRows_poly (n m k : ℕ) :
    indexedRows n m k ≤ (4*26244^k) * (n+m+1)^(5*k+1) := by
  have pos : 1 ≤ 26244^k * (n+m+1)^(5*k) := by apply Nat.succ_le_of_lt; positivity
  rw [indexedRows_eq,star_rows_eq,← indexedDim_eq]
  calc
    _ ≤ (2+2*n) * (26244^k * (n+m+1)^(5*k)) + 2*m * (26244^k * (n+m+1)^(5*k)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (indexedDim_poly n m k))
        (by simpa only [mul_one] using Nat.mul_le_mul_left (2*m) pos)
    _ = (2+2*n+2*m) * (26244^k * (n+m+1)^(5*k)) := (add_mul _ _ _).symm
    _ ≤ (4*(n+m+1)) * (26244^k * (n+m+1)^(5*k)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem indexedSize_poly (n m : ℕ) {k : ℕ} (hk : 0 < k) :
    indexedRows n m k * (m + indexedDim n m k) ≤
      (8*26244^(2*k)) * (n+m+1)^(10*k+1) := by
  have edges : m ≤ 26244^k * (n+m+1)^(5*k) := by
    calc
      _ ≤ 1 * (n+m+1)^1 := by simp; omega
      _ ≤ _ := Nat.mul_le_mul (by apply Nat.succ_le_of_lt; positivity)
        (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ ≤ (4*26244^k) * (n+m+1)^(5*k+1) *
        (26244^k * (n+m+1)^(5*k) + 26244^k * (n+m+1)^(5*k)) :=
      Nat.mul_le_mul (indexedRows_poly n m k) (Nat.add_le_add edges (indexedDim_poly n m k))
    _ = _ := by ring

end TriangleFree.Graph
