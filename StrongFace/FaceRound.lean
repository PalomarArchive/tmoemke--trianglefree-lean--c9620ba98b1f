-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBase

/-!
# Rounding a real objective by bounded comparisons

The scale is the largest absolute coordinate. Only comparisons, signs
and integer multiples of real numbers are needed. The binary search
uses one comparison per bit, with an explicit counter. Neither a real
division nor an unbounded floor is used.
-/

@[expose] public section
namespace StrongFace

variable {m : ℕ}

/-- The first pass finds the scale with two comparisons per coordinate.
The empty list gives zero. -/
noncomputable def scaleScan : List ℝ → ℝ × ℕ
  | [] => (0, 0)
  | x :: xs =>
    let t := scaleScan xs
    (max |x| t.1, t.2 + 2)

theorem scaleScan_steps (xs : List ℝ) : (scaleScan xs).2 = 2 * xs.length := by
  induction xs with
  | nil => simp [scaleScan]
  | cons x xs ih => simp [scaleScan, ih, Nat.mul_succ]

private theorem scaleScan_spec (xs : List ℝ) :
    0 ≤ (scaleScan xs).1 ∧
    (∀ x ∈ xs, |x| ≤ (scaleScan xs).1) ∧
    (0 < (scaleScan xs).1 → ∃ x ∈ xs, |x| = (scaleScan xs).1) := by
  induction xs with
  | nil => simp [scaleScan]
  | cons x xs ih =>
    rw [scaleScan]
    refine ⟨le_trans (abs_nonneg _) (le_max_left _ _), ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_max_left _ _
      · exact le_trans (ih.2.1 y hy) (le_max_right _ _)
    · intro hpos
      by_cases h : (scaleScan xs).1 ≤ |x|
      · exact ⟨x, List.mem_cons_self, (max_eq_left h).symm⟩
      · have he := max_eq_right (not_le.mp h).le
        change 0 < max |x| (scaleScan xs).1 at hpos
        rw [he] at hpos
        obtain ⟨y,hy,hy'⟩ := ih.2.2 hpos
        exact ⟨y, List.mem_cons_of_mem _ hy, hy'.trans he.symm⟩

noncomputable def roundScale (w : R m) : ℝ := (scaleScan (List.ofFn w)).1

theorem roundScale_spec {w : R m} (hne : w ≠ 0) :
    0 < roundScale w ∧ (∀ i, |w i| ≤ roundScale w) ∧ (∃ i, |w i| = roundScale w) := by
  obtain ⟨_,hbound,hhit⟩ := scaleScan_spec (List.ofFn w)
  have he (i : Fin m) : |w i| ≤ roundScale w :=
    hbound _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hpos : 0 < roundScale w := by
    by_contra! h
    apply hne
    funext i
    exact abs_eq_zero.mp (le_antisymm ((he i).trans h) (abs_nonneg _))
  obtain ⟨x,hx,hx'⟩ := hhit hpos
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨hpos,he,i,hx'⟩

/-- Recover the top bits at doubled scale, then decide the last bit.
The second component counts the exact real comparisons. -/
noncomputable def digitSearch : ℕ → ℝ → ℝ → ℤ × ℕ
  | 0, _, _ => (0, 0)
  | k+1, H, a =>
    let t := digitSearch k (2*H) a
    let j := 2*t.1
    (if ((j+1 : ℤ) : ℝ) * H ≤ a then j+1 else j, t.2+1)

theorem digitSearch_steps (k : ℕ) (H a : ℝ) : (digitSearch k H a).2 = k := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih => simp [digitSearch, ih]

theorem digitSearch_spec {k : ℕ} {H a : ℝ} (hH : 0 < H) (ha : 0 ≤ a)
    (ht : a < 2 ^ k * H) :
    let j := (digitSearch k H a).1
    0 ≤ j ∧ (j : ℝ) * H ≤ a ∧ a < ((j : ℝ)+1) * H := by
  induction k generalizing H with
  | zero => simpa [digitSearch, ha] using ht
  | succ k ih =>
    rw [pow_succ, mul_assoc] at ht
    obtain ⟨hn,hlo,hhi⟩ := ih (by positivity) ht
    rw [digitSearch]
    dsimp only
    split <;> rename_i h
    · refine ⟨by omega, h, ?_⟩
      rw [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
      linarith
    · refine ⟨by omega, ?_, ?_⟩
      · rw [Int.cast_mul, Int.cast_ofNat]
        linarith
      · rw [Int.cast_add, Int.cast_one] at h
        exact lt_of_not_ge h

/-- Every intermediate integer prefix fits in the number of bits searched. -/
theorem digitSearch_range (k : ℕ) (H a : ℝ) :
    0 ≤ (digitSearch k H a).1 ∧ (digitSearch k H a).1 < 2 ^ k := by
  induction k generalizing H with
  | zero => simp [digitSearch]
  | succ k ih =>
    have hp := ih (2*H)
    rw [digitSearch, pow_succ]
    dsimp only
    split <;> omega

/-- Two comparisons outside the binary search suffice for the magnitude
and the sign. -/
noncomputable def roundOne (H : ℝ) (L : ℤ) (x : ℝ) : ℤ × ℕ :=
  let t := digitSearch (L.natAbs.log2+1) H ((L : ℝ)*|x|)
  (if x < 0 then -t.1 else t.1, t.2+2)

noncomputable def roundRun (w : R m) (L : ℤ) : Z m × ℕ :=
  let t := scaleScan (List.ofFn w)
  let f := fun i => roundOne t.1 L (w i)
  (fun i => (f i).1, t.2 + ∑ i, (f i).2)

noncomputable def roundPrice (w : R m) (L : ℤ) : Z m := (roundRun w L).1

theorem roundPrice_steps (w : R m) (L : ℤ) :
    (roundRun w L).2 = m * (L.natAbs.log2 + 5) := by
  simp [roundRun, roundOne, scaleScan_steps, digitSearch_steps]
  ring

private theorem roundOne_spec {x H : ℝ} {L : ℤ}
    (hH : 0 < H) (hL : 0 < L) (hx : |x| ≤ H) :
    let p := (roundOne H L x).1
    (x = 0 → p = 0) ∧ |p| ≤ L ∧ (|x| = H → |p| = L) ∧
      |H * (p : ℝ) - (L : ℝ) * x| ≤ H := by
  let k := L.natAbs.log2 + 1
  let j := (digitSearch k H ((L : ℝ)*|x|)).1
  have hL' := Int.cast_pos (R := ℝ) |>.mpr hL
  have hpow : (L : ℝ) < 2 ^ k := by
    have hnat : L.natAbs < 2 ^ k := Nat.lt_log2_self
    have hInt : L < 2 ^ k := by
      have hh : (L.natAbs : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hnat
      rwa [Int.natCast_natAbs, abs_of_pos hL] at hh
    exact_mod_cast hInt
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx hL'.le)
    (mul_lt_mul_of_pos_right hpow hH)
  have hj : 0 ≤ j ∧ (j : ℝ) * H ≤ (L : ℝ) * |x| ∧
      (L : ℝ) * |x| < ((j : ℝ) + 1) * H :=
    digitSearch_spec hH (mul_nonneg hL'.le (abs_nonneg x)) ht
  obtain ⟨hn,hlo,hhi⟩ := hj
  let p := (roundOne H L x).1
  have hp : p = if x < 0 then -j else j := rfl
  have habs : |p| = j := by
    rw [hp]
    split <;> simp [abs_of_nonneg hn]
  refine ⟨?_,?_,?_,?_⟩
  · intro hx0
    apply abs_eq_zero.mp
    rw [habs]
    apply le_antisymm _ hn
    rw [hx0, abs_zero, mul_zero] at hlo
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_zero]
    exact (mul_le_mul_iff_left₀ hH).mp (by rwa [zero_mul])
  · rw [habs]
    apply (Int.cast_le (R := ℝ)).mp
    exact (mul_le_mul_iff_left₀ hH).mp (hlo.trans (mul_le_mul_of_nonneg_left hx hL'.le))
  · intro hmax
    rw [habs]
    rw [hmax] at hlo hhi
    have hlow : j ≤ L := Int.cast_le.mp ((mul_le_mul_iff_left₀ hH).mp hlo)
    have htop : L < j + 1 := by
      apply (Int.cast_lt (R := ℝ)).mp
      rw [Int.cast_add, Int.cast_one]
      exact (mul_lt_mul_iff_left₀ hH).mp hhi
    omega
  · change |H * (p : ℝ) - (L : ℝ) * x| ≤ H
    rw [hp, abs_le]
    split <;> rename_i hs
    · rw [Int.cast_neg]
      rw [abs_of_neg hs] at hlo hhi
      constructor <;> linarith
    · rw [abs_of_nonneg (not_lt.mp hs)] at hlo hhi
      constructor <;> linarith

private theorem rounded_dot_bound {w : R m} {p : Z m} {H : ℝ} {L : ℤ}
    (hH : 0 < H) (hL : 0 < L)
    (he : ∀ i, |H * (p i : ℝ) - (L : ℝ) * w i| ≤ H)
    (d : Z m) (hd : ∀ i, |d i| ≤ 1) (hw : 0 ≤ val w d) :
    -(m : ℤ) ≤ p ⬝ᵥ d := by
  have hs : (∑ _ : Fin m, -H) ≤ H * ((p ⬝ᵥ d : ℤ) : ℝ) - (L : ℝ) * val w d := by
    rw [dotProduct, Int.cast_sum, val, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Int.cast_mul, ← mul_assoc, ← mul_assoc, ← sub_mul]
    have hdi : |(d i : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast hd i
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hdi).trans (he i)
  have hlo : (∑ _ : Fin m, -H) = H * (- (m : ℝ)) := by
    simp [mul_comm]
  rw [hlo] at hs
  have hnon := mul_nonneg (Int.cast_nonneg (R := ℝ) hL.le) hw
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_neg, Int.cast_natCast]
  exact (mul_le_mul_iff_right₀ hH).mp (hs.trans (sub_le_self _ hnon))

/-- The rounded objective has the requested scale and no additional
support. A direction with nonnegative true gain can lose at most one
rounded unit per coordinate. -/
theorem round_spec {J : Finset (Fin m)} {w : R m} {L : ℤ}
    (hw : supp J w) (hne : w ≠ 0) (hL : 0 < L) :
    supp J (roundPrice w L) ∧ Bdd (roundPrice w L) L ∧
    (∃ i, |roundPrice w L i| = L) ∧
    ∀ d : Z m, (∀ i, |d i| ≤ 1) → 0 ≤ val w d → -(m : ℤ) ≤ roundPrice w L ⬝ᵥ d := by
  obtain ⟨hH,hbound,i,hi⟩ := roundScale_spec hne
  have spec (j : Fin m) := roundOne_spec hH hL (hbound j)
  exact ⟨fun j hj => (spec j).1 (hw j hj),
    fun j => (spec j).2.1, ⟨i, (spec i).2.2.1 hi⟩,
    rounded_dot_bound hH hL (fun j => (spec j).2.2.2)⟩

end StrongFace
