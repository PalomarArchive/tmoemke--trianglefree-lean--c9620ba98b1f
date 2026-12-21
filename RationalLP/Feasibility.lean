-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.StrictSpec
public import RationalLP.RatRows

@[expose] public section

/-! Exact feasibility of rational systems of weak linear inequalities. -/
namespace RationalLP
variable {n m : ℕ}

theorem qfeas_spec (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    qfeas (n,List.ofFn fun i => (List.ofFn (A i),b i)) = true ↔
      ∃ x : Fin n → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i := by
  obtain ⟨eq,h⟩ := clear_system A b
  rw [qfeas,eq,idecide_spec]
  exact exists_congr h

end RationalLP
