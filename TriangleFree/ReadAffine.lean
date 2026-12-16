-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareOutcome

@[expose] public section

/-! For an affine gate it suffices to observe the coordinates with nonzero
prices. Their singleton lengths are exact expected absolute signals. -/
namespace TriangleFree.Dual.Observations
open Finset
variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {F : Table n m ℚ} {C Ω : Type} [Fintype Ω] [Fintype C] [Nonempty C] [DecidableEq Ω]
    (P : Observations W C Ω) {c : Fin n → ℚ} {v : Fin n} {a : C}

theorem affine_local (p : Vec m) (b : ℚ)
    (changes : ∀ i j, i ≠ j → W.rev (v,i) ≠ (v,i) → W.rev (v,j) ≠ (v,j) →
      flip (A v) i j ∈ S v)
    (score : ∀ X ∈ S v, F v X = b + value p X)
    (seen : ∀ i, p i ≠ 0 → (v,i) ∈ P.visible a) (credit : Ω → ℚ)
    (pays : c v ≤ ∑ x, P.mass a x * credit x)
    (le : ∀ x, 0 < P.mass a x →
      credit x ≤ ∑ i, p i * sign (A v) i * |P.signal a x (v,i)|) :
    PairMass.AffineGate W S A F P.length c v := by
  refine ⟨changes,b,p,score,pays.trans ?_⟩
  calc
    _ ≤ ∑ x, P.mass a x * (∑ i, p i * sign (A v) i * |P.signal a x (v,i)|) := by
      refine sum_le_sum fun x _ => ?_
      rcases (P.nonneg a x).eq_or_lt with zero|pos
      · rw [← zero,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (le x pos) pos.le
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      by_cases zero : p i = 0
      · simp [zero]
      have vis : P.sees a v {i} := by
        intro j hj
        exact mem_singleton.mp hj ▸ seen i zero
      rw [P.length_eq vis,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [total,sum_singleton,mul_left_comm]

end TriangleFree.Dual.Observations
