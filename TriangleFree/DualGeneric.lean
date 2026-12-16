-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualRational
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-! Initial genericity for finite rational tables. We perturb both ports of
each wire independently. On consistent assignments these additions sum to
a single perturbation of its wire weight. Zero changes follow even without
imposing balance on the rational variation. -/
namespace TriangleFree.Dual

noncomputable section

variable {ι : Type*} [Fintype ι] {n m : ℕ}

def IndependentOn (s : Finset ι) (d : ι → ℝ) : Prop :=
  ∀ (a : ℚ) (u : ι → ℚ), (a : ℝ) + ∑ p ∈ s, (u p : ℝ) * d p = 0 →
    a = 0 ∧ ∀ p ∈ s, u p = 0

/-- At each insertion only countably many choices of the new coordinate
would give a rational relation with 1 and the previous coordinates. -/
theorem small_independent_on (s : Finset ι) {ε : ℝ} (pos : 0 < ε) :
    ∃ d : ι → ℝ, IndependentOn s d ∧ ∀ p ∈ s, 0 < d p ∧ d p < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [IndependentOn], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, ind, small⟩ := ih
    let bad : ℚ × (ι → ℚ) → ℝ :=
      fun q => -((q.1 : ℝ) + ∑ p ∈ s, (q.2 p : ℝ) * d p) / (q.2 i : ℝ)
    have notsub : ¬ Set.Ioo 0 ε ⊆ Set.range bad := by
      intro sub
      exact pos.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range bad).mono sub))
    obtain ⟨x, hx, outside⟩ := Set.not_subset.mp notsub
    let f := Function.update d i x
    have old (p : ι) (hp : p ∈ s) : f p = d p :=
      Function.update_of_ne (show p ≠ i by rintro rfl; contradiction) _ _
    have new : f i = x := Function.update_self _ _ _
    refine ⟨f, ?_, ?_⟩
    · intro a u eq
      have keep : ∑ p ∈ s, (u p : ℝ) * f p = ∑ p ∈ s, (u p : ℝ) * d p :=
        Finset.sum_congr rfl fun p hp => by rw [old p hp]
      rw [Finset.sum_insert hi, keep, new] at eq
      have zero : u i = 0 := by
        by_contra h
        apply outside
        refine ⟨(a,u), ?_⟩
        dsimp only [bad]
        apply (div_eq_iff (show ↑(u i) ≠ (0 : ℝ) from Rat.cast_ne_zero.mpr h)).mpr
        linarith only [eq]
      rw [zero, Rat.cast_zero, zero_mul, zero_add] at eq
      obtain ⟨ha, hu⟩ := ind a u eq
      refine ⟨ha, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hin
      · exact zero
      · exact hu p hin
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hin
      · rw [new]
        exact hx
      · rw [old _ hin]
        exact small p hin

def perturb (F : Table n m ℚ) (d : Port n m → ℝ) : Table n m ℝ :=
  fun v X => (F v X : ℝ) + priceScore d v X

/-- Signed coefficients are allowed. The quantity called a mean is the
signed sum of the bit against the coefficients at its own gate. -/
def Generic (S : Domain n m) (G : Table n m ℝ) : Prop :=
  ∀ α : Table n m ℚ, expect S (liftTable ℝ α) G = 0 →
    ∀ p, mean S α p = 0

theorem perturb_value (S : Domain n m) (F α : Table n m ℚ) (d : Port n m → ℝ) :
    expect S (liftTable ℝ α) (perturb F d) =
      (↑(expect S α F) : ℝ) + ∑ p, (↑(mean S α p) : ℝ) * d p := by
  rw [← lift_expect ℝ]
  have change : expect S (liftTable ℝ α) (perturb F d) =
      expect S (liftTable ℝ α) (liftTable ℝ F) + expect S (liftTable ℝ α) (priceScore d) := by
    simp only [expect, avg, perturb, liftTable, mul_add, Finset.sum_add_distrib]
  rw [change, Fintype.sum_prod_type, add_right_inj]
  apply Finset.sum_congr rfl
  intro v _
  simp only [← lift_mean ℝ]
  simp only [mean, avg, priceScore, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem generic_of_independent (S : Domain n m) (F : Table n m ℚ)
    {d : Port n m → ℝ} (hi : IndependentOn Finset.univ d) : Generic S (perturb F d) := by
  intro α h p
  rw [perturb_value] at h
  exact (hi (expect S α F) (mean S α) h).2 p (Finset.mem_univ _)

theorem close_perturb (S : Domain n m) (F : Table n m ℚ) {ε : ℝ} (hp : 0 < ε)
    {d : Port n m → ℝ} (hd : ∀ p, 0 < d p ∧ d p < ε / (m + 1)) :
    Close S (liftTable ℝ F) (perturb F d) ε := by
  intro v X _
  have denom : 0 < (m : ℝ) + 1 := by positivity
  have nonneg : 0 ≤ priceScore d v X := by
    unfold priceScore
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hd (v,i)).1.le (by unfold indicator; split <;> simp)
  simp only [liftTable, perturb, sub_add_cancel_left, abs_neg, abs_of_nonneg nonneg]
  calc
    _ ≤ ∑ _ : Fin m, ε / (m + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold indicator
      split
      · rw [mul_one]; exact (hd (v,i)).2.le
      · rw [mul_zero]; exact (div_pos hp denom).le
    _ = ε / (m + 1) * (m : ℝ) := by simp [mul_comm]
    _ ≤ ε / (m + 1) * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right one_pos.le) (div_pos hp denom).le
    _ = ε := div_mul_cancel₀ _ denom.ne'

theorem generic_perturbations (S : Domain n m) (F : Table n m ℚ) {ε : ℝ} (hp : 0 < ε) :
    ∃ d : Port n m → ℝ, IndependentOn Finset.univ d ∧
      Close S (liftTable ℝ F) (perturb F d) ε ∧ Generic S (perturb F d) := by
  obtain ⟨d, hi, small⟩ := small_independent_on (Finset.univ : Finset (Port n m))
    (div_pos hp (show 0 < (m : ℝ) + 1 by positivity))
  exact ⟨d, hi, close_perturb S F hp fun p => small p (Finset.mem_univ _),
    generic_of_independent S F hi⟩

/-- The outstanding search obligation only concerns generic perturbations
of the given finite rational instance. Rational scores suffice for the conclusion. -/
theorem approx_of_generic_search {W : Wires n m} {S : Domain n m} {F : Table n m ℚ}
    (search : ∀ d : Port n m → ℝ, IndependentOn Finset.univ d → Generic S (perturb F d) →
      ∃ (R : Family n m) (A : Assignment n m) (C : Certificate W S (perturb F d) R),
        ValidRows W R ∧ Tight C A) : Approx W S F := by
  apply Approx.rational (K := ℝ)
  apply approx_of_certificates
  intro ε hp
  obtain ⟨d, hi, small, gen⟩ := generic_perturbations S F hp
  exact ⟨perturb F d, small, search d hi gen⟩

end
end TriangleFree.Dual
