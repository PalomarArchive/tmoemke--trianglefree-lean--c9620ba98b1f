-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! A bounded system has a vertex on the positive side of a linear
functional as soon as it has any point on that side. The proof uses
no full-dimensionality assumption. -/
namespace TriangleFree.Strong
open Finset

variable {ι : Type} [Fintype ι] {m : ℕ}

theorem active (A : ι → Fin m → ℝ) (b : ι → ℝ) (t : Fin m → ℝ)
    (blocks : ∀ v : Fin m → ℝ, v ≠ 0 → ∃ i, 0 < A i ⬝ᵥ v)
    (start : ∃ w, (∀ i, A i ⬝ᵥ w ≤ b i) ∧ 0 < t ⬝ᵥ w) :
    ∃ w, (∀ i, A i ⬝ᵥ w ≤ b i) ∧ 0 < t ⬝ᵥ w ∧
      ∀ v : Fin m → ℝ, (∀ i, A i ⬝ᵥ w = b i → A i ⬝ᵥ v = 0) → v = 0 := by
  classical
  let T (w : Fin m → ℝ) := univ.filter (fun i => A i ⬝ᵥ w = b i)
  let S := univ.powerset.filter fun J =>
    ∃ w, (∀ i, A i ⬝ᵥ w ≤ b i) ∧ 0 < t ⬝ᵥ w ∧ T w = J
  have ne : S.Nonempty := by
    obtain ⟨w, hw, ht⟩ := start
    exact ⟨T w, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), w, hw, ht, rfl⟩⟩
  obtain ⟨J,hJ,hmax⟩ := S.exists_max_image card ne
  obtain ⟨w,hw,ht,rfl⟩ := (mem_filter.mp hJ).2
  refine ⟨w,hw,ht,fun v hv => ?_⟩
  by_contra hn
  obtain ⟨u,hu,huv,htu⟩ : ∃ u : Fin m → ℝ, u ≠ 0 ∧
      (∀ i, A i ⬝ᵥ w = b i → A i ⬝ᵥ u = 0) ∧ 0 ≤ t ⬝ᵥ u := by
    rcases le_total 0 (t ⬝ᵥ v) with hh|hh
    · exact ⟨v,hn,hv,hh⟩
    · exact ⟨-v,neg_ne_zero.mpr hn,fun i hi => by rw [dotProduct_neg,hv i hi,neg_zero],
        by rw [dotProduct_neg]; exact neg_nonneg.mpr hh⟩
  let L := univ.filter fun i => 0 < A i ⬝ᵥ u
  obtain ⟨a,ha⟩ := blocks u hu
  obtain ⟨j,hj,hmin⟩ := L.exists_min_image (fun i => (b i - A i ⬝ᵥ w) / (A i ⬝ᵥ u))
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have pos := (mem_filter.mp hj).2
  let r := (b j - A j ⬝ᵥ w) / (A j ⬝ᵥ u)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (hw j)) pos.le
  let z := w + r • u
  have eval (c : Fin m → ℝ) : c ⬝ᵥ z = c ⬝ᵥ w + r * (c ⬝ᵥ u) := by
    rw [show z = w + r • u from rfl, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have ok (i) : A i ⬝ᵥ z ≤ b i := by
    rw [eval, add_comm, ← le_sub_iff_add_le]
    rcases lt_or_ge 0 (A i ⬝ᵥ u) with hi|hi
    · exact (le_div_iff₀ hi).mp (hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hr hi).trans (sub_nonneg.mpr (hw i))
  have good : 0 < t ⬝ᵥ z := by
    rw [eval]
    exact add_pos_of_pos_of_nonneg ht (mul_nonneg hr htu)
  have bigger : T w ⊂ T z := by
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩,fun h => ?_⟩
    · have eq := (mem_filter.mp hi).2
      rw [eval,huv i eq,mul_zero,add_zero,eq]
    · have hz : j ∈ T z := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rw [eval,show r * (A j ⬝ᵥ u) = b j - A j ⬝ᵥ w from div_mul_cancel₀ _ pos.ne',
          add_sub_cancel]
      exact pos.ne' (huv j (mem_filter.mp (h hz)).2)
  exact (card_lt_card bigger).not_ge (hmax (T z)
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),z,ok,good,rfl⟩))

end TriangleFree.Strong
