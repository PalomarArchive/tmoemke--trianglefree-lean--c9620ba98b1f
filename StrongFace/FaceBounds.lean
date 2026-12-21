-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceMatrix
public import StrongFace.FaceCutDef
public import StrongFace.FacePack

/-! Quantitative estimates for the selected rows of an integer basis. -/

@[expose] public section

namespace StrongFace

variable {m : ℕ} {M : Mat m} {p : Z m} {I : Finset (Fin m)} {T L : ℤ}

theorem det_bound (hs : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (m.factorial : ℤ) := by
  simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hs

/-- Contribution of the selected rows to the adjugate expansion. -/
def delta (M : Mat m) (I : Finset (Fin m)) (p : Z m) (k : Fin m) : ℤ :=
  ∑ i ∈ I, normal M i k * (M i ⬝ᵥ p)

theorem delta_bound (hs : ∀ i j, |M i j| ≤ 1) (hT : 0 ≤ T)
    (ht : ∀ i ∈ I, |M i ⬝ᵥ p| ≤ T) :
    Bdd (delta M I p) ((m : ℤ) * m.factorial * T) := by
  intro k
  calc
    |delta M I p k| ≤ ∑ i ∈ I, |normal M i k * (M i ⬝ᵥ p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, (m.factorial : ℤ) * T := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (normal_bound hs i k) (ht i hi) (abs_nonneg _) (by positivity)
    _ ≤ ∑ _i : Fin m, (m.factorial : ℤ) * T :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (by intros; positivity)
    _ = _ := by simp [mul_assoc]

theorem incomplete {J : Finset (Fin m)} (hs : ∀ i j, |M i j| ≤ 1)
    (hne : M.det ≠ 0) (hT : 0 ≤ T) (ht : ∀ i ∈ I, |M i ⬝ᵥ p| ≤ T)
    (hu : ∀ i, i ∉ I → ∀ j, M i j = if j = i then 1 else 0)
    (hp : supp J p) (hbig : ∃ k, (m : ℤ) * m.factorial * T < |p k|) :
    ¬J ⊆ I := by
  intro hJI
  obtain ⟨k, hk⟩ := hbig
  have he : delta M I p k = M.det * p k := by
    rw [← adj_expansion M p k]
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi
    have hz : p i = 0 := hp i (fun h => hi (hJI h))
    simp [dotProduct, hu i hi, hz]
  have h := delta_bound hs hT ht k
  rw [he, abs_mul] at h
  have hl : 1 ≤ |M.det| := by
    have := abs_pos.mpr hne
    omega
  exact hk.not_ge ((le_mul_of_one_le_left (abs_nonneg _) hl).trans h)

private theorem sign_abs_le_one (z : ℤ) : |z.sign| ≤ 1 := by
  by_cases h : z = 0
  · simp [h]
  · exact (Int.abs_sign_of_ne_zero h).le

theorem cut_bound (hs : ∀ i j, |M i j| ≤ 1) (hT : 0 ≤ T)
    (ht : ∀ i ∈ I, |M i ⬝ᵥ p| ≤ T) (hp : Bdd p L) (hl : 0 ≤ L) :
    Bdd (cut M I p) ((m.factorial : ℤ) * L + (m : ℤ) * m.factorial * T) := by
  intro i
  change |M.det.sign * (M.det * p i - delta M I p i)| ≤ _
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (sign_abs_le_one _))
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (det_bound hs) hl))
    (delta_bound hs hT ht i)

theorem cut_pos {d : Z m} (hs : ∀ i j, |M i j| ≤ 1) (hne : M.det ≠ 0)
    (hT : 0 ≤ T) (ht : ∀ i ∈ I, |M i ⬝ᵥ p| ≤ T) (hd : ∀ i, |d i| ≤ 1)
    (hgap : (m : ℤ) * ((m : ℤ) * m.factorial * T) < p ⬝ᵥ d) :
    0 < cut M I p ⬝ᵥ d := by
  have he : cut M I p ⬝ᵥ d = |M.det| * (p ⬝ᵥ d) - M.det.sign * (delta M I p ⬝ᵥ d) := by
    rw [← Int.sign_mul_self_eq_abs]
    simp only [cut, delta, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
      mul_sub, sub_mul, Finset.sum_mul, mul_assoc]
  have hl : 1 ≤ |M.det| := by
    have := abs_pos.mpr hne
    omega
  have hg : 0 ≤ p ⬝ᵥ d := le_trans (by positivity) hgap.le
  rw [he, sub_pos]
  calc
    _ ≤ |M.det.sign * (delta M I p ⬝ᵥ d)| := le_abs_self _
    _ ≤ |delta M I p ⬝ᵥ d| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (sign_abs_le_one _)
    _ ≤ _ := abs_product_bound (delta_bound hs hT ht) hd
    _ < _ := hgap
    _ ≤ _ := le_mul_of_one_le_left hg hl

end StrongFace
