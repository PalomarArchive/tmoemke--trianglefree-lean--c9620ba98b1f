-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LaminarDual

@[expose] public section

/-!
Preserve the support bound in the finite limit. There is no need to
bound a sequence of multipliers. Only finitely many pairs consisting
of a row family and an assignment can occur. The same argument also
keeps the property of having one selected test in each row.
-/
namespace TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m}

/-- The restriction on rows and assignments is independent of the objective. -/
theorem exact_restricted {F : Table n m ℝ} (keep : Family n m → Assignment n m → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ G, Close S F G ε ∧
      ∃ R A, keep R A ∧ Exact W S G R A) :
    ∃ R A, keep R A ∧ Exact W S F R A := by
  classical
  by_contra! hbad
  let pairs := Finset.univ.filter fun p : Family n m × Assignment n m =>
    keep p.1 p.2 ∧ ValidRows W p.1 ∧ Feasible W S p.2
  have candidate {G : Table n m ℝ} {R A} (hk : keep R A) (hz : Exact W S G R A) : (R, A) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hz.1, hz.2.1⟩
  have bad (p : ↥pairs) : ∃ ν : Table n m ℝ, Admissible W S p.val.1 ν ∧
      eval p.val.2 F < expect S ν F := by
    obtain ⟨ok, rows, feasible⟩ := (Finset.mem_filter.mp p.property).2
    by_contra! all
    exact hbad _ _ ok ⟨rows, feasible, all⟩
  choose witness hw using bad
  obtain ⟨_, _, R₀, A₀, k₀, e₀⟩ := h 1 one_pos
  let violation (p : ↥pairs) := expect S (witness p) F - eval p.val.2 F
  obtain ⟨p, _, least⟩ := Finset.univ.exists_min_image violation
    ⟨⟨(R₀,A₀), candidate k₀ e₀⟩, Finset.mem_univ _⟩
  have hp : 0 < violation p := sub_pos.mpr (hw p).2
  let δ : ℝ := violation p / (2 * n + 1)
  have hd : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hd' : 0 < δ := div_pos hp hd
  have eq : δ * (2 * n + 1) = violation p := div_mul_cancel₀ _ hd.ne'
  obtain ⟨G, close, R, A, keepG, hG⟩ := h δ hd'
  let q : ↥pairs := ⟨(R,A), candidate keepG hG⟩
  have gap : violation p ≤ expect S (witness q) F - eval A F := least q (Finset.mem_univ _)
  have law : Admissible W S R (witness q) := (hw q).1
  have h₁ := expect_close law.1 close
  have h₂ := expect_close (local_point hG.2.1) close.symm
  rw [expect_point hG.2.1.1, expect_point hG.2.1.1] at h₂
  have h₃ := hG.2.2 _ law
  linarith only [h₁, h₂, h₃, eq, gap, hd']

end TriangleFree.Dual

namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {F : Table n m ℚ}
    {Z : Assignment n m}

theorem bounded_dual (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z) :
    ∃ (R : Family n m) (A : Assignment n m), R.card ≤ n*m ∧ (∀ r ∈ R, Position.ones A r = 1) ∧
      Dual.Exact W D F R A := by
  let keep := fun R : Family n m => fun A : Assignment n m =>
    R.card ≤ n*m ∧ ∀ r ∈ R, Position.ones A r = 1
  suffices ∃ R A, keep R A ∧ Dual.Exact W D (liftTable ℝ F) R A by
    obtain ⟨R,A,⟨small,one⟩,exact⟩ := this
    exact ⟨R,A,small,one,exact.rational⟩
  apply exact_restricted keep
  intro ε pos
  obtain ⟨d,ind,close,_⟩ := generic_perturbations D F pos
  obtain ⟨T,small⟩ := perturbed_terminal exchange feas ind
  exact ⟨_,close,T.rows,T.assignment,
    ⟨small,fun r hr => (Position.ones_eq_one _ _).mpr (T.one r hr)⟩,T.optimal⟩

end TriangleFree.Search
