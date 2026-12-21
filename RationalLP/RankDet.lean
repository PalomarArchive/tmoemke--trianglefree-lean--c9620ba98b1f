-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankCore
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The integer map contracts the row in its rounded direction. Its
inverse, up to a common positive factor, expands witness volume. -/
namespace RationalLP.Strict
open Matrix

variable {m N : ℕ} {u v : Fin m → ℤ}

private theorem length_bounds (hm : 0 < m) (hN : 0 < N) (r : Rounded N u v) :
    (scale m N : ℝ)^2 ≤ castRow v ⬝ᵥ castRow v ∧
    castRow v ⬝ᵥ castRow v < (denom m N : ℝ) := by
  have b : m < block m N := by
    have hm' : m ≤ m ^ 2 := by nlinarith
    have hn' : 64 * m^2 ≤ 64 * m^2 * N := Nat.le_mul_of_pos_right _ hN
    unfold block
    omega
  have p : 0 < (scale m N : ℝ) := by unfold scale; positivity
  unfold dotProduct
  constructor
  · obtain ⟨i,hi⟩ := r.peak
    have eq : |castRow v i| = (scale m N : ℝ) := by unfold castRow; exact_mod_cast hi
    rw [← eq, sq_abs,sq]
    exact Finset.single_le_sum (f := fun j => castRow v j * castRow v j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ _)
  · calc
      _ ≤ ∑ _ : Fin m, (scale m N : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq,← sq_abs]
        have hj : |castRow v j| ≤ (scale m N : ℝ) := by unfold castRow; exact_mod_cast r.bound j
        gcongr
      _ = (m : ℝ) * (scale m N : ℝ)^2 := by simp
      _ < (denom m N : ℝ) := by
        rw [denom,Nat.cast_mul,Nat.cast_pow]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast b) (by positivity)

theorem expand_det (hm : 0 < m) (hN : 0 < N) (r : Rounded N u v) :
    1 + 1 / (block m N : ℝ) ≤ (expand N v).det := by
  obtain ⟨lo,hi⟩ := length_bounds hm hN r
  have hb : 0 < (block m N : ℝ) := by unfold block; positivity
  rw [expand,← smul_vecMulVec,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul,← div_eq_inv_mul]
  apply add_le_add_right
  rw [div_le_div_iff₀ hb (sub_pos.mpr hi),one_mul,mul_comm _ (block m N : ℝ)]
  apply le_trans (sub_le_self _ ((sq_nonneg _).trans lo))
  rw [denom,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left lo hb.le

private theorem outer_apply {R : Type} [CommRing R] (x y : Fin m → R) :
    vecMulVec x x *ᵥ y = (x ⬝ᵥ y) • x := by
  ext i
  simp [mulVec,vecMulVec,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm]

private theorem contract_apply (N : ℕ) (v a : Fin m → ℤ) :
    castRow (contract N v *ᵥ a) =
      (denom m N : ℝ) • castRow a - (castRow v ⬝ᵥ castRow a) • castRow v := by
  rw [contract,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,outer_apply]
  ext i
  simp [castRow,dotProduct]

theorem expand_pair (hm : 0 < m) (hN : 0 < N) (r : Rounded N u v)
    (z : Fin m → ℝ) (a : Fin m → ℤ) :
    (expand N v *ᵥ z) ⬝ᵥ castRow (contract N v *ᵥ a) =
      (denom m N : ℝ) * (z ⬝ᵥ castRow a) := by
  have hp := sub_pos.mpr (length_bounds hm hN r).2
  rw [expand,Matrix.add_mulVec,one_mulVec,Matrix.smul_mulVec,outer_apply,contract_apply]
  simp only [add_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  rw [dotProduct_comm z (castRow v)]
  field_simp
  ring

end RationalLP.Strict
