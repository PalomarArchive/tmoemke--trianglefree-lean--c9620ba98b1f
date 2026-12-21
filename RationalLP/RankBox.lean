-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankCore

@[expose] public section

/-! A short integer solution and a bound on the rows give a small simplex
of strict solutions. Its edges are the standard basis vectors. -/
namespace RationalLP.Strict
open Matrix
variable {m L : ℕ} {R : (Fin m → ℤ) → Prop}

/-- Only the product of the row and solution bounds enters the search.
The factorial is included to avoid computing it in the graph application. -/
def Small (R : (Fin m → ℤ) → Prop) (L : ℕ) : Prop :=
  ∃ (p : Fin m → ℤ) (d : ℕ), 0 < d ∧
    (∀ i, (d : ℤ) * |p i| ≤ (2 : ℤ)^L * m.factorial) ∧
    ∀ a, R a → 0 < a ⬝ᵥ p ∧ ∀ j, |a j| < (d : ℤ)

noncomputable def height (m L : ℕ) : ℝ := (2 : ℝ)^L * (m.factorial : ℝ) + 1

structure Safe (R : (Fin m → ℤ) → Prop) (L : ℕ) (z : Fin m → ℝ) : Prop where
  size : ∀ i, |z i| ≤ height m L
  pos : ∀ a, R a → 0 < z ⬝ᵥ castRow a

theorem Small.simplex (h : Small R L) :
    ∃ z, Safe R L z ∧ ∀ j, Safe R L (z + Pi.single j (1 : ℝ)) := by
  obtain ⟨p,d,hd,hp,good⟩ := h
  let z := (d : ℝ) • castRow p
  have base (i) : |z i| ≤ (2:ℝ)^L * (m.factorial : ℝ) := by
    change |(d : ℝ) * (p i : ℝ)| ≤ _
    rw [abs_mul,abs_of_pos (by positivity : 0 < (d : ℝ))]
    exact_mod_cast hp i
  have margin (a) (ha : R a) : (d : ℝ) ≤ z ⬝ᵥ castRow a := by
    unfold z
    rw [smul_dotProduct,smul_eq_mul,dotProduct_comm]
    have e : ((a ⬝ᵥ p : ℤ) : ℝ) = castRow a ⬝ᵥ castRow p := by
      simp [castRow,dotProduct]
    rw [← e]
    apply le_mul_of_one_le_right (by positivity)
    exact_mod_cast Int.add_one_le_iff.mpr (good _ ha).1
  refine ⟨z,⟨fun i => (base i).trans (le_add_of_nonneg_right zero_le_one),
    fun a ha => lt_of_lt_of_le (by positivity) (margin a ha)⟩,fun j => ?_⟩
  constructor
  · intro k
    exact (abs_add_le _ _).trans (add_le_add (base k)
      (by by_cases eq : k = j <;> simp [eq]))
  · intro a ha
    rw [add_dotProduct,single_dotProduct,one_mul]
    have h : |castRow a j| < (d : ℝ) := by
      unfold castRow
      exact_mod_cast (good _ ha).2 j
    linarith [(abs_lt.mp h).1,margin a ha]

theorem safe_matrix (h : Small R L) (U : Matrix (Fin m) (Fin m) ℝ)
    (bd : ∀ z, Safe R L z → ∀ i, |(U *ᵥ z) i| ≤ 2 * height m L) :
    ∀ i j, |U i j| ≤ 4 * height m L := by
  obtain ⟨z,center,perturbed⟩ := h.simplex
  intro i j
  have hi := bd _ (perturbed j) i
  rw [mulVec_add,mulVec_single_one,Pi.add_apply,Matrix.col_apply] at hi
  rw [show U i j = ((U *ᵥ z) i + U i j) - (U *ᵥ z) i by ring]
  exact (abs_sub _ _).trans ((add_le_add hi (bd _ center i)).trans (by linarith))

end RationalLP.Strict
