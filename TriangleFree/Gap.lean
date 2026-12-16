-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Run

@[expose] public section

/-! A block of m rounds halves the gap. This argument uses only finite sums
and rational inequalities, including when a run has already stopped. -/
namespace TriangleFree
variable {m : ℕ} {S : Finset (Word m)} {M N X : Word m} {w : Vec m} {solve : Solver m}

theorem dist_le_dim (M N : Word m) : dist M N ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℕ) := by
      unfold dist
      apply Finset.sum_le_sum
      intro i _
      split <;> simp
    _ = m := by simp

/-- A steepest move earns at least the current optimality gap divided by m. -/
theorem Step.gap_le (step : Step S w M N) (start : M ∈ S) (opt : Best S w X) :
    value w X - value w M ≤ (value w N - value w M) * m := by
  have ne : M ≠ N := fun h => step.2.1.ne (congrArg (value w) h)
  have one : (1 : ℚ) ≤ dist M N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (dist_zero_iff M N).mp ne)
  calc
    _ ≤ (value w X - value w M) * dist M N :=
      le_mul_of_one_le_right (sub_nonneg.mpr (opt.2 _ start)) one
    _ ≤ _ := step.2.2 _ opt.1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (dist_le_dim M X))
      (sub_nonneg.mpr step.2.1.le)

def gap (w : Vec m) (X M : Word m) : ℚ := value w X - value w M

/-- One round either leaves an optimum fixed or achieves the step guarantee. -/
theorem run_gap_step (ok : Valid S w solve) (start : M ∈ S) (opt : Best S w X)
    (i : ℕ) :
    gap w X (run solve M (i+1)) ≤ gap w X (run solve M i) ∧
    gap w X (run solve M i) ≤
      (gap w X (run solve M i) - gap w X (run solve M (i+1))) * m := by
  have hm := (run_spec ok start i).1
  obtain ⟨K, hx, hr⟩ := ok _ hm
  rw [run_succ]
  unfold gap
  rcases advance_spec hm hx hr with ⟨he, hb⟩ | step
  · rw [he, sub_self, zero_mul]
    exact ⟨le_rfl, sub_nonpos.mpr (hb.2 X opt.1)⟩
  · refine ⟨sub_le_sub_left step.2.1.le _, ?_⟩
    rw [sub_sub_sub_cancel_left]
    exact step.gap_le hm opt

/-- For j elapsed rounds the starting gap times m dominates the remaining
gap times m + j. This telescopes without division by the dimension. -/
theorem run_gap_block (ok : Valid S w solve) (start : M ∈ S) (opt : Best S w X)
    (i j : ℕ) :
    gap w X (run solve M (i+j)) * ((m : ℚ) + j) ≤ gap w X (run solve M i) * m := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hmono, hstep⟩ := run_gap_step ok start opt (i+j)
    have hj := mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg (α := ℚ) j)
    rw [Nat.add_succ, Nat.cast_succ]
    linarith only [ih, hj, hmono, hstep]

theorem run_gap_halves (ok : Valid S w solve) (start : M ∈ S) (opt : Best S w X)
    (i : ℕ) :
    2 * gap w X (run solve M (i+m)) ≤ gap w X (run solve M i) := by
  by_cases hm : m = 0
  · have eq : X = run solve M i :=
      (dist_zero_iff _ _).mp (Nat.eq_zero_of_le_zero ((dist_le_dim _ _).trans hm.le))
    rw [show i + m = i by rw [hm, Nat.add_zero], gap, eq]
    simp
  have hp : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  apply le_of_mul_le_mul_right _ hp
  linarith only [run_gap_block ok start opt i m]

theorem run_gap_pow (ok : Valid S w solve) (start : M ∈ S) (opt : Best S w X)
    (b : ℕ) :
    2 ^ b * gap w X (run solve M (m*b)) ≤ gap w X M := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (run_gap_halves ok start opt (m*b))
      (by positivity)).trans ih

/-- If every strictly positive gap is at least δ and the initial gap is
less than 2^b times δ, exactly m*b rounds suffice, including m = 0. -/
theorem run_best_of_gap (ok : Valid S w solve) (start : M ∈ S) (opt : Best S w X)
    (b : ℕ) {δ : ℚ} (upper : gap w X M < 2 ^ b * δ)
    (lower : ∀ Z ∈ S, 0 < gap w X Z → δ ≤ gap w X Z) :
    Best S w (run solve M (m*b)) := by
  have hz := (run_spec ok start (m*b)).1
  refine ⟨hz, fun Z hZ => (opt.2 Z hZ).trans (sub_nonpos.mp ?_)⟩
  apply le_of_not_gt
  intro pos
  exact upper.not_ge ((mul_le_mul_of_nonneg_left (lower _ hz pos) (by positivity)).trans
    (run_gap_pow ok start opt b))

/-- One sign bit and the binary lengths of the absolute numerator and
positive denominator. The numerator zero uses one bit. -/
def weightBits (w : Vec m) : ℕ :=
  m + (∑ i, ((w i).num.natAbs.log2 + 1)) + ∑ i, ((w i).den.log2 + 1)

def commonDen (w : Vec m) : ℕ := ∏ i, (w i).den

theorem commonDen_pos (w : Vec m) : 0 < (commonDen w : ℚ) :=
  Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (w i).den_pos)

theorem scaled_value_int (w : Vec m) (N : Word m) :
    ∃ z : ℤ, value w N * commonDen w = (z : ℚ) := by
  have point (i : Fin m) : ∃ z : ℤ, (w i * bit (N i)) * commonDen w = (z : ℚ) := by
    obtain ⟨k, hk⟩ : (w i).den ∣ commonDen w :=
      Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
    unfold bit
    split
    · refine ⟨(w i).num * k, ?_⟩
      rw [mul_one, hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num,
        Int.cast_mul, Int.cast_natCast]
    · exact ⟨0, by simp⟩
  choose z hz using point
  exact ⟨∑ i, z i, by simp only [value, Finset.sum_mul, hz, Int.cast_sum]⟩

theorem positive_gap_lower (p : 0 < gap w X M) :
    1 / (commonDen w : ℚ) ≤ gap w X M := by
  rw [div_le_iff₀ (commonDen_pos w)]
  have hp := mul_pos p (commonDen_pos w)
  obtain ⟨x, hx⟩ := scaled_value_int w X
  obtain ⟨a, ha⟩ := scaled_value_int w M
  rw [gap, sub_mul, hx, ha, ← Int.cast_sub] at hp ⊢
  have hi : (0 : ℤ) < x - a := by exact_mod_cast hp
  exact_mod_cast Int.add_one_le_iff.mpr hi

theorem gap_upper (w : Vec m) (X M : Word m) :
    gap w X M < 2 ^ weightBits w * (1 / (commonDen w : ℚ)) := by
  let A := ∑ i, ((w i).num.natAbs.log2 + 1)
  let B := ∑ i, ((w i).den.log2 + 1)
  have hd : commonDen w ≤ 2 ^ B := by
    unfold B commonDen
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => Nat.lt_log2_self.le
  have term (i : Fin m) : |w i| ≤ (2 : ℚ) ^ A := by
    have le : (w i).num.natAbs.log2 + 1 ≤ A :=
      Finset.single_le_sum (f := fun j => (w j).num.natAbs.log2 + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hnum : (w i).num.natAbs ≤ 2 ^ A :=
      Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) le)
    have hden : (1 : ℚ) ≤ (w i).den := by exact_mod_cast (w i).den_pos
    calc
      _ = |((w i).num : ℚ)| / (w i).den := by
        conv => lhs; rw [← Rat.num_div_den (w i), abs_div]
        rw [abs_of_pos (show (0 : ℚ) < (w i).den from Nat.cast_pos.mpr (w i).den_pos)]
      _ ≤ |((w i).num : ℚ)| := div_le_self (abs_nonneg _) hden
      _ = ((w i).num.natAbs : ℚ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      _ ≤ _ := by exact_mod_cast hnum
  have hg : gap w X M ≤ m * (2 : ℚ)^A := by
    rw [gap, ← dot_diff, dot]
    calc
      _ ≤ ∑ _ : Fin m, (2 : ℚ)^A := by
        apply Finset.sum_le_sum
        intro i _
        apply le_trans _ (term i)
        unfold diff bit
        cases X i <;> cases M i <;> simp [abs_nonneg, le_abs_self, neg_le_abs]
      _ = _ := by simp
  have hm : (m : ℚ) < 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
  change gap w X M < 2 ^ (m + A + B) * (1 / (commonDen w : ℚ))
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (commonDen_pos w), pow_add, pow_add]
  calc
    _ < (2 : ℚ)^m * 2^A * (commonDen w : ℚ) :=
      mul_lt_mul_of_pos_right (hg.trans_lt (mul_lt_mul_of_pos_right hm (by positivity)))
        (commonDen_pos w)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)

/-- The reference point only needs to be feasible. Neither an optimum nor
a gap bound needs to be supplied to the algorithm. -/
theorem run_best (ok : Valid S w solve) (start : M ∈ S) :
    Best S w (run solve M (m * weightBits w)) := by
  obtain ⟨X, hx, hbest⟩ := S.exists_max_image (value w) ⟨M, start⟩
  exact run_best_of_gap ok start (X := X) ⟨hx, hbest⟩ (weightBits w)
    (gap_upper w X M) (fun _ _ hp => positive_gap_lower hp)

end TriangleFree
