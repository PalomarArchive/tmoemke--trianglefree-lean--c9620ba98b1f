-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBounds
public import StrongFace.FaceBudget

/-!
# Updating the determinant and all normals after a pivot

Every basis starts at the identity and replaces a single row at a time.
The stored determinant and adjugate columns allow each successful pivot to
use only dot products, integer arithmetic and exact divisions. In particular
the permutation formula for the determinant need never be evaluated.
-/

@[expose] public section

namespace StrongFace

open Finset

variable {m : ℕ}

/-- The entries are stored by column. -/
structure Cofactors (m : ℕ) where
  D : ℤ
  v : Fin m → Z m

namespace Cofactors

/-- Mathematical specification of the stored data. -/
def ofMatrix (M : Mat m) : Cofactors m := ⟨M.det, normal M⟩

def initial (m : ℕ) : Cofactors m := ⟨1, fun j i => if i = j then 1 else 0⟩

theorem initial_spec : initial m = ofMatrix 1 := by
  simp [initial, ofMatrix]
  funext j i
  simp [normal, Matrix.one_apply]

/-- For a new row d, u k is its dot product with old column k. -/
def products (c : Cofactors m) (d : Z m) : Z m := fun k => d ⬝ᵥ c.v k

def correction (c : Cofactors m) (u : Z m) (j k : Fin m) : ℤ :=
  (if j = k then c.D else 0) - u k

def numerator (c : Cofactors m) (u : Z m) (j k i : Fin m) : ℤ :=
  u j * c.v k i + c.correction u j k * c.v j i

/-- Compute m dot products once, then update each of the m² entries. -/
def pivot (c : Cofactors m) (j : Fin m) (d : Z m) : Cofactors m :=
  let u := c.products d
  ⟨u j, fun k i => c.numerator u j k i / c.D⟩

private theorem fixed_column (M : Mat m) (j : Fin m) (d : Z m) (i : Fin m) :
    normal (M.updateRow j d) j i = normal M j i := by
  simp only [normal, Matrix.adjugate_apply, Matrix.updateRow_idem]

private theorem normal_dot (M : Mat m) (a k : Fin m) :
    M a ⬝ᵥ normal M k = if a = k then M.det else 0 := by
  change (M * M.adjugate) a k = _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

/-- The pivot numerator is exactly divisible by the previous determinant. -/
theorem numerator_eq (M : Mat m) (j : Fin m) (d : Z m) (k i : Fin m) :
    (ofMatrix M).numerator ((ofMatrix M).products d) j k i =
      M.det * normal (M.updateRow j d) k i := by
  let A := M.updateRow j d
  let e := (if j = k then M.det else 0) - d ⬝ᵥ normal M k
  have row (a : Fin m) : A a ⬝ᵥ normal M k =
      (if a = k then M.det else 0) - (if a = j then e else 0) := by
    by_cases h : a = j
    · subst a
      rw [ite_eq_left rfl]
      simp only [A, Matrix.updateRow_self, e, sub_sub_cancel]
    · rw [ite_eq_right h, sub_zero, ← normal_dot]
      simp only [A, Matrix.updateRow_ne h]
  have h := adj_expansion A (normal M k) i
  simp only [row, mul_sub, sum_sub_distrib, mul_ite, mul_zero] at h
  simp only [sum_ite_eq', mem_univ, ite_eq_left] at h
  unfold A at h
  rw [fixed_column, update_det] at h
  change (d ⬝ᵥ normal M j) * normal M k i + e * normal M j i = _
  rw [← h]
  ring

theorem pivot_spec {M : Mat m} (hn : M.det ≠ 0) (j : Fin m) (d : Z m) :
    (ofMatrix M).pivot j d = ofMatrix (M.updateRow j d) := by
  unfold pivot
  dsimp only
  rw [show (ofMatrix M).products d j = (M.updateRow j d).det from (update_det M j d).symm]
  congr 1
  funext k i
  rw [numerator_eq]
  exact Int.mul_ediv_cancel_left _ hn


variable {M : Mat m} {d : Z m}

private theorem updated_small (hs : ∀ i j, |M i j| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (j : Fin m) : ∀ i l, |M.updateRow j d i l| ≤ 1 := by
  intro i l
  by_cases h : i = j
  · subst i
    rw [Matrix.updateRow_self]
    exact hd l
  · rw [Matrix.updateRow_ne h]
    exact hs i l

theorem products_bound (hs : ∀ i j, |M i j| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (k : Fin m) : |(ofMatrix M).products d k| ≤ (m.factorial : ℤ) := by
  rw [products, ofMatrix, ← update_det]
  exact det_bound (updated_small hs hd k)

/-- All partial sums in the m dot products are small in any summation order. -/
theorem partial_bound (hs : ∀ i j, |M i j| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (k : Fin m) (s : Finset (Fin m)) :
    |∑ i ∈ s, d i * normal M k i| ≤ base m ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, |d i * normal M k i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (m.factorial : ℤ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hd i)).trans (normal_bound hs k i)
    _ ≤ ∑ _i : Fin m, (m.factorial : ℤ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; positivity)
    _ ≤ _ := by simpa using mfact_le m

theorem pivot_bound (hs : ∀ i j, |M i j| ≤ 1) (hn : M.det ≠ 0) (hd : ∀ i, |d i| ≤ 1)
    (j : Fin m) :
    let c := (ofMatrix M).pivot j d
    |c.D| ≤ m.factorial ∧ ∀ k i, |c.v k i| ≤ m.factorial := by
  rw [pivot_spec hn]
  exact ⟨det_bound (updated_small hs hd j), normal_bound (updated_small hs hd j)⟩

/-- All signed temporaries for one adjugate entry have at most
2(m+2)²+2 magnitude bits. This also covers cancellation in the numerator. -/
theorem pivot_temporaries (hs : ∀ i j, |M i j| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (j k i : Fin m) :
    let c := ofMatrix M
    let u := c.products d
    let B : ℤ := 2 ^ (2 * (m + 2)^2 + 1)
    |c.correction u j k| ≤ B ∧ |u j * c.v k i| ≤ B ∧
      |c.correction u j k * c.v j i| ≤ B ∧ |c.numerator u j k i| ≤ B := by
  let c := ofMatrix M
  let u := c.products d
  let b := base m
  have hb : 1 ≤ b := (base_gt_one m).le
  have hb0 : 0 ≤ b := (base_pos m).le
  have he : (2 : ℤ) ^ (2 * (m+2)^2 + 1) = 2 * b^2 := by
    unfold b base
    rw [pow_succ', mul_comm 2 ((m+2)^2), pow_mul]
  have hu (l) : |u l| ≤ b := (products_bound hs hd l).trans (factorial_le_base m)
  have hv (l) : |c.v l i| ≤ b := (normal_bound hs l i).trans (factorial_le_base m)
  have hD : |M.det| ≤ b := (det_bound hs).trans (factorial_le_base m)
  have hcorr : |c.correction u j k| ≤ 2 * b := by
    have h : |if j = k then c.D else 0| ≤ b := by
      split
      · exact hD
      · simpa using hb0
    rw [correction, two_mul]
    exact (abs_sub _ _).trans (add_le_add h (hu k))
  have small : b * b ≤ 2 * b^2 := by rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) (by decide)
  rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · exact hcorr.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hb (by decide)) (by decide))
  · rw [abs_mul]
    exact (mul_le_mul (hu j) (hv k) (abs_nonneg _) hb0).trans small
  · rw [abs_mul, sq, ← mul_assoc]
    exact mul_le_mul hcorr (hv j) (abs_nonneg _) (by positivity)
  · rw [numerator_eq, abs_mul]
    have hn := (normal_bound (updated_small hs hd j) k i).trans (factorial_le_base m)
    exact (mul_le_mul hD hn (abs_nonneg _) hb0).trans small

end Cofactors
end StrongFace
