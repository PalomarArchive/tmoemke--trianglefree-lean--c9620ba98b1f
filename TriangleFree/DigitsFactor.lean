-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DigitsReply
public import TriangleFree.Factor

@[expose] public section

/-! The degree bonus uses the original common denominator. Even when some
edges have negative weight, it costs at most three extra bits per coefficient
and a logarithmic overhead on the normalized optimal value. -/
namespace TriangleFree

variable {n m : ℕ} {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop}
  {w : Vec m} {v : ℚ} {ask : Finset (Fin m) → Bool}

/-- The sum of absolute weights is itself the gap of two words. -/
theorem sum_abs_scaled (w : Vec m) :
    (∃ z : ℤ, (∑ i, |w i|) * commonDen w = (z : ℚ)) ∧
    |(∑ i, |w i|) * commonDen w| < 2 ^ weightBits w := by
  let X : Word m := fun i => decide (0 ≤ w i)
  let Y : Word m := fun i => decide (¬ 0 ≤ w i)
  have he : ∑ i, |w i| = gap w X Y := by
    rw [gap, value, value, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ w i
    · simp [X, Y, h, not_lt.mpr h, bit, abs_of_nonneg h]
    simp [X, Y, h, bit, abs_of_neg (not_le.mp h)]
  rw [he]
  exact scaled_gap w X Y

theorem weight_scaled (w : Vec m) (i : Fin m) :
    (∃ z : ℤ, w i * commonDen w = (z : ℚ)) ∧
    |w i * commonDen w| < 2 ^ weightBits w := by
  have he : w i = gap w (Graph.single i) Graph.emptyWord := by
    simp [gap, value, Graph.single, Graph.emptyWord, bit]
  rw [he]
  exact scaled_gap w _ _

namespace Graph

variable (G : Graph n m)

theorem factorWeights_scaled (w : Vec m) (i : Fin m) :
    (∃ z : ℤ, G.factorWeights w i * commonDen w = (z : ℚ)) ∧
    |G.factorWeights w i * commonDen w| < 2 ^ (weightBits w + 3) := by
  obtain ⟨⟨a, ha⟩, ab⟩ := weight_scaled w i
  obtain ⟨⟨d, hd⟩, db⟩ := sum_abs_scaled w
  have eq : G.factorWeights w i * commonDen w =
      w i * commonDen w + (commonDen w + (∑ j, |w j|) * commonDen w) * 2 := by
    rw [factorWeights_apply]
    ring
  rw [eq]
  constructor
  · exact ⟨a + (commonDen w + d) * 2, by rw [ha, hd]; norm_cast⟩
  have dc : (commonDen w : ℚ) ≤ 2 ^ weightBits w := by exact_mod_cast commonDen_le w
  rw [pow_add]
  norm_num only [show (2 : ℚ) ^ 3 = 8 by norm_num]
  rw [abs_lt] at ab db ⊢
  constructor <;> linarith only [ab, db, dc, commonDen_pos w]

theorem factorWeights_bits (w : Vec m) (i : Fin m) :
    FitsBits (G.factorWeights w i) (weightBits w + 3) := by
  have h : commonDen w < 2 ^ (weightBits w + 3) :=
    (commonDen_le w).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact fitsBits_of_scaled (Nat.cast_pos.mp (commonDen_pos w)) h
    (G.factorWeights_scaled w i).1 (G.factorWeights_scaled w i).2

theorem weightBits_factorWeights_le (w : Vec m) :
    weightBits (G.factorWeights w) ≤ m * (1 + 2 * (weightBits w + 3)) := by
  rw [weightBits_eq_sum]
  simpa using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => (G.factorWeights_bits w i).bound

theorem factor_gap_scaled (w : Vec m) (X Y : Word m) :
    (∃ z : ℤ, gap (G.factorWeights w) X Y * commonDen w = (z : ℚ)) ∧
    |gap (G.factorWeights w) X Y * commonDen w| < 2 ^ (weightBits w + m.log2 + 4) := by
  let term (i : Fin m) := (G.factorWeights w i * commonDen w) * (bit (X i) - bit (Y i))
  have eq : gap (G.factorWeights w) X Y * commonDen w = ∑ i, term i := by
    rw [gap, value, value, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold term
    ring
  rw [eq]
  have point (i : Fin m) :
      (∃ z : ℤ, term i = (z : ℚ)) ∧ |term i| ≤ 2 ^ (weightBits w + 3) := by
    obtain ⟨⟨z, hz⟩, h⟩ := G.factorWeights_scaled w i
    unfold term
    constructor
    · refine ⟨z * ((if X i then 1 else 0) - (if Y i then 1 else 0)), ?_⟩
      rw [hz]
      simp [bit]
    cases X i <;> cases Y i <;> simp [bit, -abs_mul, h.le]
  constructor
  · choose z hz using fun i => (point i).1
    exact ⟨∑ i, z i, by rw [Int.cast_sum]; exact Finset.sum_congr rfl fun i _ => hz i⟩
  have hm : (m : ℚ) < 2 ^ (m.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := m))
  calc
    _ ≤ ∑ i, |term i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (2 : ℚ) ^ (weightBits w + 3) :=
      Finset.sum_le_sum fun i _ => (point i).2
    _ = m * (2 : ℚ) ^ (weightBits w + 3) := by simp
    _ < 2 ^ (m.log2 + 1) * (2 : ℚ) ^ (weightBits w + 3) :=
      mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem factor_reply_bits (exactK : Exact S M K)
    (reply : Correct M K (G.factorWeights w) (some (v, ask))) :
    FitsBits v (weightBits w + m.log2 + 4) := by
  have h : m * commonDen w < 2 ^ (weightBits w + m.log2 + 4) :=
    (dim_mul_commonDen_lt w).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact reply_bits_of_scaled exactK reply (Nat.cast_pos.mp (commonDen_pos w)) h
    (G.factor_gap_scaled w)

end Graph
end TriangleFree
