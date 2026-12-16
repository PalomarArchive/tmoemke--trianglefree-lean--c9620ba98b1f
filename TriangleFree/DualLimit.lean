-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualBounds

@[expose] public section

/-! Removing perturbations by a finite minimum over row families and assignments.
No convergence of prices, charges, distributions or other witnesses is needed. -/
namespace TriangleFree.Dual

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {W : Wires n m} {S : Domain n m} {A : Assignment n m}
  {F G μ : Table n m K} {R : Family n m} {ε : K}

def Close (S : Domain n m) (F G : Table n m K) (ε : K) : Prop :=
  ∀ v, ∀ X ∈ S v, |F v X - G v X| ≤ ε

omit [IsStrictOrderedRing K] in
theorem Close.symm (h : Close S F G ε) : Close S G F ε :=
  fun v X hx => by rw [abs_sub_comm]; exact h v X hx

theorem expect_close (law : LocalLaw W S μ) (small : Close S F G ε) :
    expect S μ F - expect S μ G ≤ n * ε := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _v : Fin n, ε := by
      apply Finset.sum_le_sum
      intro v _
      unfold avg
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ X ∈ S v, μ v X * ε := by
          apply Finset.sum_le_sum
          intro X hx
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (small v X hx))
            (law.nonneg v X hx)
        _ = ε := by rw [← Finset.sum_mul, law.unit, one_mul]
    _ = _ := by simp

/-- Only the tables are perturbed. This hypothesis follows, for example,
from arbitrarily small additive wire perturbations with exact tight witnesses. -/
def Approx (W : Wires n m) (S : Domain n m) (F : Table n m K) : Prop :=
  ∀ ε : K, 0 < ε → ∃ G, Close S F G ε ∧ ∃ R A, Exact W S G R A

theorem approx_of_certificates
    (h : ∀ ε : K, 0 < ε → ∃ G, Close S F G ε ∧
      ∃ (R : Family n m) (A : Assignment n m) (C : Certificate W S G R),
        ValidRows W R ∧ Tight C A) : Approx W S F := by
  intro ε hp
  obtain ⟨G, small, R, A, C, rows, ht⟩ := h ε hp
  exact ⟨G, small, R, A, tight_bound rows ht⟩

/-- An exact upper bound by one laminar family holds at the unperturbed scores.
A different violating distribution for each family and assignment would leave
a positive minimum violation, which a sufficiently small perturbation preserves. -/
theorem exact_of_perturbations (h : Approx W S F) : ∃ R A, Exact W S F R A := by
  classical
  by_contra! hbad
  let pairs := Finset.univ.filter fun p : Family n m × Assignment n m =>
    ValidRows W p.1 ∧ Feasible W S p.2
  have candidate {G : Table n m K} {R A} (hz : Exact W S G R A) : (R, A) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1, hz.2.1⟩
  have bad (p : ↥pairs) : ∃ ν : Table n m K, Admissible W S p.val.1 ν ∧
      eval p.val.2 F < expect S ν F := by
    obtain ⟨rows, feasible⟩ := (Finset.mem_filter.mp p.property).2
    by_contra! all
    exact hbad _ _ ⟨rows, feasible, all⟩
  choose witness hw using bad
  obtain ⟨_, _, R₀, A₀, e₀⟩ := h 1 one_pos
  let violation (p : ↥pairs) := expect S (witness p) F - eval p.val.2 F
  obtain ⟨p, _, least⟩ := Finset.univ.exists_min_image violation
    ⟨⟨(R₀,A₀), candidate e₀⟩, Finset.mem_univ _⟩
  have hp : 0 < violation p := sub_pos.mpr (hw p).2
  let δ : K := violation p / (2 * n + 1)
  have hd : 0 < 2 * (n : K) + 1 := by positivity
  have hd' : 0 < δ := div_pos hp hd
  have eq : δ * (2 * n + 1) = violation p := div_mul_cancel₀ _ hd.ne'
  obtain ⟨G, close, R, A, hG⟩ := h δ hd'
  let q : ↥pairs := ⟨(R,A), candidate hG⟩
  have gap : violation p ≤ expect S (witness q) F - eval A F := least q (Finset.mem_univ _)
  have law : Admissible W S R (witness q) := (hw q).1
  have h₁ := expect_close law.1 close
  have h₂ := expect_close (local_point hG.2.1) close.symm
  rw [expect_point hG.2.1.1, expect_point hG.2.1.1] at h₂
  have h₃ := hG.2.2 _ law
  linarith only [h₁, h₂, h₃, eq, gap, hd']

end TriangleFree.Dual
