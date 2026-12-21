-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBase
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer

/-! Integer normals to the rows of a basis, with determinant bounds. -/

@[expose] public section

namespace StrongFace

open Matrix

variable {m : ℕ}

/-- The cofactor row of index `j`, viewed as a column of the adjugate. -/
def normal (M : Mat m) (j : Fin m) : Z m := fun i => M.adjugate i j

theorem normal_bound {M : Mat m} (hs : ∀ i j, |M i j| ≤ 1) (j i : Fin m) :
    |normal M j i| ≤ (m.factorial : ℤ) := by
  have hb (k : Fin m) : |(Pi.single i (1 : ℤ) : Z m) k| ≤ ((1 : ℕ) : ℤ) := by
    rw [Pi.single_apply]
    split <;> simp
  have hM (a b : Fin m) : |Mᵀ a b| ≤ (1 : ℕ) := by simpa using hs b a
  change |cramer Mᵀ (Pi.single i 1) j| ≤ _
  simpa using abs_cramer_le hM hb j

theorem update_det (M : Mat m) (j : Fin m) (d : Z m) :
    (M.updateRow j d).det = d ⬝ᵥ normal M j := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    dotProduct_comm d]
  rfl

theorem normal_unit {M : Mat m} {i : Fin m} (hi : ∀ j, M i j = if j = i then 1 else 0)
    (j : Fin m) : normal M j i = if j = i then M.det else 0 := by
  have hrow : Pi.single i (1 : ℤ) = M i := by
    funext k
    rw [Pi.single_apply, hi]
  rw [normal, adjugate_apply, hrow]
  by_cases h : j = i
  · rw [ite_eq_left h, h, updateRow_eq_self]
  · rw [ite_eq_right h, det_updateRow_eq_zero (Ne.symm h)]

theorem adj_expansion (M : Mat m) (p : Z m) (k : Fin m) :
    ∑ i, normal M i k * (M i ⬝ᵥ p) = M.det * p k := by
  change (M.adjugate *ᵥ (M *ᵥ p)) k = _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rfl

end StrongFace
