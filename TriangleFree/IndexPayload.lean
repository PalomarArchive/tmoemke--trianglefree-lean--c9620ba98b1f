-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexSize
public import TriangleFree.LpCalls
public import TriangleFree.Uniform

@[expose] public section

/-! A single polynomial in the vertex, edge and input weight encoding sizes.
Both kinds of LP use the same bound, including the normalization, objective,
right hand sides and the repeated zero tests. -/
namespace TriangleFree.Graph
open Lp

theorem indexedEntryCount_poly (n m : ℕ) {k : ℕ} (hk : 0 < k) :
    entryCount (m + indexedDim n m k) (indexedRows n m k + (m+n) + 2 + (2+2*m)) ≤
      18*26244^(2*k) * (n+m+1)^(10*k+1) := by
  let N := n+m+1
  let U := 26244^k * N^(5*k)
  have size : N ≤ U := by
    calc
      _ = 1 * N^1 := by simp
      _ ≤ _ := Nat.mul_le_mul (by apply Nat.succ_le_of_lt; positivity)
        (Nat.pow_le_pow_right (by omega) (by omega))
  have pos : 1 ≤ U := by omega
  have large : N ≤ U*N := by simpa only [one_mul] using Nat.mul_le_mul_right N pos
  have dim : m + indexedDim n m k + 1 ≤ 2 * U := by
    have d : indexedDim n m k ≤ U := indexedDim_poly n m k
    omega
  have rows : indexedRows n m k + (m+n) + 2 + (2+2*m) + 1 ≤ 9 * (U*N) := by
    have r : indexedRows n m k ≤ 4 * (U*N) := by
      refine (indexedRows_poly n m k).trans ?_
      unfold U N
      exact le_of_eq (by ring)
    omega
  have pad (p r : ℕ) : entryCount p r ≤ (p+1)*(r+1) := by
    rw [entryCount,mul_add,add_mul,mul_one,one_mul,mul_comm p r]
    omega
  refine (pad _ _).trans ((Nat.mul_le_mul dim rows).trans ?_)
  unfold U N
  exact le_of_eq (by ring)

theorem indexedPayload_cost (n m B : ℕ) {k : ℕ} (hk : 0 < k) :
    payload n m (indexedDim n m k) (indexedRows n m k) k B ≤
      18*(11+k.log2)*26244^(2*k) * (n+m+B+1)^(10*k+2) := by
  have bits : 3+k.log2 + 2 * (B + m.log2 + 4) ≤ (11+k.log2)*(n+m+B+1) := by
    rw [add_mul, mul_add k.log2, mul_one]
    have := Nat.log2_le_self m
    omega
  refine (Nat.mul_le_mul (indexedEntryCount_poly n m hk) bits).trans ?_
  calc
    _ ≤ 18*26244^(2*k) * (n+m+B+1)^(10*k+1) * ((11+k.log2)*(n+m+B+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

theorem indexedPayload_poly (n : ℕ) {m k : ℕ} (w : Vec m) (hk : 0 < k) :
    (m+1)*rounds m * payload n m (indexedDim n m k) (indexedRows n m k) k (weightBits w) ≤
      36*(11+k.log2)*26244^(2*k) * (n+m+weightBits w+1)^(10*k+6) := by
  let N := n+m+weightBits w+1
  have calls : (m+1)*rounds m ≤ N * (2*N^3) :=
    Nat.mul_le_mul (by omega) ((rounds_cubic m).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  refine (Nat.mul_le_mul calls (indexedPayload_cost n m (weightBits w) hk)).trans ?_
  unfold N
  exact le_of_eq (by ring)

end TriangleFree.Graph
