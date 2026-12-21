-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCutDef

/-!
Project the real objective onto the pivot coordinates. On differences
annihilated by all remaining normals, the new objective is the old one
scaled by the absolute determinant. The integer residual exposes the
corresponding face.
-/

@[expose] public section

namespace StrongFace
open Finset

variable {m : ℕ} {M : Mat m} {I J : Finset (Fin m)} {d p : Z m} {w : R m}

theorem reprice_supp (hu : ∀ i, i ∉ I → ∀ j, M i j = if j = i then 1 else 0) :
    supp I (reprice M I w) := by
  intro k hk
  unfold reprice
  rw [sum_eq_zero, mul_zero]
  intro j hj
  rw [normal_unit (hu k hk), ite_eq_right (show j ≠ k by rintro rfl; contradiction),
    Int.cast_zero, zero_mul]

private theorem adj_val (M : Mat m) (w : R m) (k : Fin m) :
    ∑ i, (normal M i k : ℝ) * val w (M i) = (M.det : ℝ) * w k := by
  unfold val
  simp only [mul_sum]
  rw [sum_comm]
  have entry (j : Fin m) :
      ∑ i, normal M i k * M i j = M.det * (if k = j then 1 else 0) := by
    simpa only [dotProduct_single, mul_one, Pi.single_apply] using
      adj_expansion M (Pi.single j 1) k
  have term (j : Fin m) :
      ∑ i, (normal M i k : ℝ) * (w j * (M i j : ℝ)) =
        ↑(M.det * (if k = j then 1 else 0)) * w j := by
    rw [← entry, Int.cast_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring
  simp_rw [term]
  simp

theorem reprice_val (hu : ∀ i, i ∉ I → ∀ j, M i j = if j = i then 1 else 0)
    (hd : ∀ j ∈ J, j ∉ I → d ⬝ᵥ normal M j = 0) (hw : supp J w) :
    val (reprice M I w) d = ((|M.det| : ℤ) : ℝ) * val w d := by
  have expand (A : Finset (Fin m)) :
      val (reprice M A w) d = (M.det.sign : ℝ) *
        ∑ i ∈ A, (↑(d ⬝ᵥ normal M i) : ℝ) * val w (M i) := by
    rw [val]
    simp only [reprice, dotProduct, Int.cast_sum, Int.cast_mul, mul_assoc,
      ← mul_sum, sum_mul]
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have same : val (reprice M I w) d = val (reprice M univ w) d := by
    rw [expand, expand]
    congr 1
    apply sum_subset (subset_univ _)
    intro i _ hi
    by_cases hj : i ∈ J
    · rw [hd i hj hi, Int.cast_zero, zero_mul]
    · have h : val w (M i) = w i := by simp [val, hu i hi]
      rw [h, hw i hj, mul_zero]
  rw [same]
  change ∑ k, ((M.det.sign : ℝ) * ∑ i, (normal M i k : ℝ) * val w (M i)) * (d k : ℝ) = _
  rw [val, mul_sum]
  exact sum_congr rfl fun k _ => by
    rw [adj_val, ← mul_assoc, ← Int.cast_mul, Int.sign_mul_self_eq_abs, mul_assoc]

theorem cut_zero (hu : ∀ i, i ∉ I → ∀ j, M i j = if j = i then 1 else 0)
    (hd : ∀ j ∈ J, j ∉ I → d ⬝ᵥ normal M j = 0) (hp : supp J p) :
    cut M I p ⬝ᵥ d = 0 := by
  let c : R m := fun k => (p k : ℝ)
  have hc : supp J c := fun k hk => by simp [c, hp k hk]
  have h := reprice_val hu hd hc
  have item (k : Fin m) :
      (cut M I p k : ℝ) = ((|M.det| : ℤ) : ℝ) * c k - reprice M I c k := by
    simp only [cut, mul_sub, ← mul_assoc, Int.sign_mul_self_eq_abs,
      Int.cast_sub, Int.cast_mul, Int.cast_sum, reprice, val, dotProduct, c]
    exact congrArg (fun z => _ - (M.det.sign : ℝ) * z)
      (sum_congr rfl fun i _ => congrArg (fun z => (normal M i k : ℝ) * z)
        (sum_congr rfl fun _ _ => mul_comm _ _))
  apply Int.cast_injective (α := ℝ)
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, item, sub_mul, sum_sub_distrib,
    mul_assoc, ← mul_sum, Int.cast_zero]
  exact sub_eq_zero.mpr h.symm

end StrongFace
