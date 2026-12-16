-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Gap

@[expose] public section

/-! Exact optimal values need only the bit length of a normalized difference
of two words. This also applies to nonpositive optima, when no edge is taken. -/
namespace TriangleFree

variable {m : ℕ} {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop}
  {w : Vec m} {v : ℚ} {ask : Finset (Fin m) → Bool} {b D : ℕ}

/-- The convention used in `weightBits`, including a sign bit and one bit for zero. -/
def ratBits (q : ℚ) : ℕ :=
  1 + (q.num.natAbs.log2 + 1) + (q.den.log2 + 1)

theorem weightBits_eq_sum (w : Vec m) : weightBits w = ∑ i, ratBits (w i) := by
  simp [weightBits, ratBits, Finset.sum_add_distrib]

/-- Separate binary bounds on the reduced numerator and denominator. -/
def FitsBits (q : ℚ) (b : ℕ) : Prop :=
  q.num.natAbs < 2 ^ b ∧ q.den < 2 ^ b

theorem FitsBits.bound (h : FitsBits v b) : ratBits v ≤ 1 + 2 * b := by
  have hd := (Nat.log2_lt v.den_pos.ne').mpr h.2
  have hn : v.num.natAbs.log2 < b := by
    by_cases hz : v.num.natAbs = 0
    · rw [hz, Nat.log2_zero]
      omega
    exact (Nat.log2_lt hz).mpr h.1
  unfold ratBits
  omega

/-- Canceling common factors can only shrink both components. -/
theorem fitsBits_of_scaled (hd : 0 < D) (small : D < 2 ^ b)
    (integral : ∃ z : ℤ, v * D = (z : ℚ)) (mag : |v * D| < 2 ^ b) :
    FitsBits v b := by
  obtain ⟨z, eq⟩ := integral
  have form : v = Rat.divInt z (D : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_pos.mpr hd).ne']
    exact eq
  have den : v.den ≤ D := by
    rw [form, Rat.den_divInt, ite_eq_right (by exact_mod_cast hd.ne'), Int.natAbs_natCast]
    exact Nat.div_le_self ..
  refine ⟨?_, den.trans_lt small⟩
  have ab : (v.num.natAbs : ℚ) = |v * v.den| := by
    rw [Rat.mul_den_eq_num, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have num : (v.num.natAbs : ℚ) < 2 ^ b := by
    rw [ab, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) v.den)]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) D)] at mag
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr den) (abs_nonneg v)).trans_lt mag
  exact_mod_cast num

theorem commonDen_le_denBits (w : Vec m) :
    commonDen w ≤ 2 ^ (∑ i, ((w i).den.log2 + 1)) := by
  unfold commonDen
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => Nat.lt_log2_self.le

theorem commonDen_le (w : Vec m) : commonDen w ≤ 2 ^ weightBits w :=
  (commonDen_le_denBits w).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

theorem dim_mul_commonDen_lt (w : Vec m) : m * commonDen w < 2 ^ weightBits w := by
  unfold weightBits
  rw [pow_add]
  have dim : m < 2 ^ (m + ∑ i, ((w i).num.natAbs.log2 + 1)) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  exact (mul_lt_mul_of_pos_right dim (Nat.cast_pos.mp (commonDen_pos w))).trans_le
    (Nat.mul_le_mul_left _ (commonDen_le_denBits w))

/-- Scaling by the product of input denominators handles arbitrary signed weights. -/
theorem scaled_gap (w : Vec m) (X Y : Word m) :
    (∃ z : ℤ, gap w X Y * commonDen w = (z : ℚ)) ∧
    |gap w X Y * commonDen w| < 2 ^ weightBits w := by
  constructor
  · obtain ⟨x, hx⟩ := scaled_value_int w X
    obtain ⟨y, hy⟩ := scaled_value_int w Y
    exact ⟨x - y, by rw [gap, sub_mul, hx, hy, Int.cast_sub]⟩
  have upper (A B : Word m) := gap_upper w A B
  have pos := upper X Y
  have neg := upper Y X
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (commonDen_pos w)] at pos neg
  refine abs_lt.mpr ⟨?_, pos⟩
  rw [gap, ← neg_sub (value w Y), neg_mul]
  exact neg_lt_neg neg

/-- A nonempty exact optimal face contains a normalized word difference.
The order of subtraction is chosen to match the signed LP objective. -/
theorem reply_gap (exactK : Exact S M K) (reply : Correct M K w (some (v, ask))) :
    ∃ N ∈ S, M ≠ N ∧ v * dist M N = gap w N M := by
  obtain ⟨upper, ⟨_, face⟩, _⟩ := reply
  obtain ⟨N, member, ne, atom, _⟩ := face_atom exactK upper face
  refine ⟨N, member, ne, ?_⟩
  have eq := atom.2.2
  rw [dot_ray, div_eq_iff (dist_pos ne).ne', dot_diff] at eq
  exact eq.symm

theorem reply_bits_of_scaled (exactK : Exact S M K)
    (reply : Correct M K w (some (v, ask))) (hd : 0 < D) (small : m * D < 2 ^ b)
    (scale : ∀ X Y, (∃ z : ℤ, gap w X Y * D = (z : ℚ)) ∧
      |gap w X Y * D| < 2 ^ b) : FitsBits v b := by
  obtain ⟨N, _, ne, hv⟩ := reply_gap exactK reply
  have pos : 0 < dist M N := Nat.cast_pos.mp (dist_pos ne)
  apply fitsBits_of_scaled (Nat.mul_pos pos hd)
    ((Nat.mul_le_mul_right D (dist_le_dim M N)).trans_lt small)
  · rw [Nat.cast_mul, ← mul_assoc, hv]
    exact (scale N M).1
  rw [Nat.cast_mul, ← mul_assoc, hv]
  exact (scale N M).2

/-- The optimal value of every feasible LP query fits in the original input
bit budget for each of the numerator and denominator. -/
theorem reply_bits (exactK : Exact S M K) (reply : Correct M K w (some (v, ask))) :
    FitsBits v (weightBits w) :=
  reply_bits_of_scaled exactK reply (Nat.cast_pos.mp (commonDen_pos w))
    (dim_mul_commonDen_lt w) (scaled_gap w)

end TriangleFree
