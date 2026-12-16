-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Dual

@[expose] public section

/-! The search can take place over a larger ordered field. All unperturbed
scores and local changes in the graph application can still be rational. -/
namespace TriangleFree.Dual

variable {n m : ℕ} (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {W : Wires n m} {S : Domain n m} {A : Assignment n m}
  {F μ : Table n m ℚ} {R : Family n m}

def liftTable (F : Table n m ℚ) : Table n m K := fun v X => (F v X : K)

theorem lift_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (↑(∑ i ∈ s, f i) : K) = ∑ i ∈ s, (f i : K) :=
  map_sum (Rat.castHom K) f s

theorem lift_eval (A : Assignment n m) (F : Table n m ℚ) :
    eval A (liftTable K F) = (↑(eval A F) : K) := by
  simp only [eval, liftTable, lift_sum]

theorem lift_expect (S : Domain n m) (μ F : Table n m ℚ) :
    expect S (liftTable K μ) (liftTable K F) = (↑(expect S μ F) : K) := by
  simp only [expect, avg, liftTable, lift_sum, Rat.cast_mul]

theorem lift_rowScore (r : Row n m) :
    liftTable K (rowScore r) = rowScore r := by
  funext v X
  simp only [liftTable, rowScore, lift_sum, apply_ite Rat.cast, Rat.cast_zero, test, Rat.cast_natCast]

theorem lift_mean (S : Domain n m) (μ : Table n m ℚ) (p : Port n m) :
    mean S (liftTable K μ) p = (↑(mean S μ p) : K) := by
  simp only [mean, avg, liftTable, indicator, lift_sum, Rat.cast_mul, apply_ite Rat.cast,
    Rat.cast_one, Rat.cast_zero]

theorem lift_admissible (ok : Admissible W S R μ) : Admissible W S R (liftTable K μ) := by
  refine ⟨⟨fun v X hx => Rat.cast_nonneg.mpr (ok.1.nonneg v X hx), ?_, ?_⟩, ?_⟩
  · intro v
    unfold liftTable
    rw [← lift_sum, ok.1.unit, Rat.cast_one]
  · intro p
    rw [lift_mean, lift_mean, ok.1.agree]
  · intro r hr
    rw [← lift_rowScore, lift_expect]
    simpa only [Rat.cast_one] using (Rat.cast_le (K := K)).mpr (ok.2 r hr)

variable {K}

theorem Exact.rational (h : Exact W S (liftTable K F) R A) : Exact W S F R A := by
  refine ⟨h.1, h.2.1, fun ν ok => ?_⟩
  have hh := h.2.2 _ (lift_admissible K ok)
  rw [lift_eval, lift_expect] at hh
  exact Rat.cast_le.mp hh

theorem exact_rational_of_perturbations (h : Approx W S (liftTable K F)) :
    ∃ R A, Exact W S F R A := by
  obtain ⟨R, A, ha⟩ := exact_of_perturbations h
  exact ⟨R, A, ha.rational⟩

theorem Approx.rational (h : Approx W S (liftTable K F)) : Approx W S F := by
  intro ε hp
  refine ⟨F, ?_, exact_rational_of_perturbations h⟩
  intro v X _
  simpa only [sub_self, abs_zero] using hp.le

theorem lemma_seven_rational {D : Type*} {b : Port n m → D → ℚ} {l : Lengths n m ℚ}
    (h : Approx W S (liftTable K F)) (ha : Feasible W S A)
    (opt : ∀ B, Feasible W S B → eval B F ≤ eval A F)
    (rates : VectorRates W b l) {c : Fin n → ℚ} (given : Supply S A F l c) :
    ∑ v, c v ≤ 0 :=
  lemma_seven h.rational ha opt rates given

end TriangleFree.Dual
