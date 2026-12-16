-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualLimit

@[expose] public section

/-! Small changes at a fixed optimum. The local masses need not be normalized.
Only inequalities tight at the reference require a derivative test. -/
namespace TriangleFree.Dual

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {W : Wires n m} {S : Domain n m} {A B : Assignment n m}
  {F α : Table n m K} {R : Family n m}

theorem small_step {ι : Type*} (s : Finset ι) (a b : ι → K)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ (a i = 0 → 0 ≤ b i)) :
    ∃ δ : K, 0 < δ ∧ ∀ θ : K, 0 ≤ θ → θ ≤ δ →
      ∀ i ∈ s, 0 ≤ a i + θ * b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert j s _ ih =>
    obtain ⟨δ, hp, ok⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨a₀, b₀⟩ := h j (Finset.mem_insert_self _ _)
    have one : ∃ ε : K, 0 < ε ∧ ∀ θ : K, 0 ≤ θ → θ ≤ ε → 0 ≤ a j + θ * b j := by
      by_cases good : 0 ≤ b j
      · exact ⟨1, one_pos, fun θ hθ _ => add_nonneg a₀ (mul_nonneg hθ good)⟩
      · have ap := lt_of_le_of_ne a₀ (fun eq => good (b₀ eq.symm))
        have bp := neg_pos.mpr (lt_of_not_ge good)
        refine ⟨a j / (-b j), div_pos ap bp, fun θ _ le => ?_⟩
        have := (le_div_iff₀ bp).mp le
        rw [mul_neg] at this
        exact neg_le_iff_add_nonneg.mp this
    obtain ⟨ε, he, hj⟩ := one
    refine ⟨min δ ε, lt_min hp he, ?_⟩
    intro θ hθ le i hi
    rcases Finset.mem_insert.mp hi with rfl | hs
    · exact hj θ hθ (le_min_iff.mp le).2
    · exact ok θ hθ (le_min_iff.mp le).1 i hs

def change (S : Domain n m) (A : Assignment n m) (α : Table n m K)
    (v : Fin n) (f : Word m → K) : K :=
  ∑ X ∈ S v, α v X * (f X - f (A v))

def gain (S : Domain n m) (A : Assignment n m) (α F : Table n m K) : K :=
  ∑ v, change S A α v (F v)

def shift (S : Domain n m) (A : Assignment n m) (α : Table n m K) (θ : K) :
    Table n m K :=
  fun v X => θ * α v X + (1 - θ * ∑ Y ∈ S v, α v Y) * point A v X

def drift (S : Domain n m) (A : Assignment n m) (α : Table n m K) (p : Port n m) : K :=
  change S A α p.1 (fun X => indicator (X p.2))

structure Moves (W : Wires n m) (S : Domain n m) (R : Family n m)
    (A : Assignment n m) (α : Table n m K) : Prop where
  nonneg : ∀ v, ∀ X ∈ S v, 0 ≤ α v X
  agree : ∀ p, drift S A α (W.rev p) = drift S A α p
  row : ∀ r ∈ R, eval A (rowScore r) = (1 : K) → 0 ≤ gain S A α (rowScore r)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_shift (ha : ∀ v, A v ∈ S v) (α : Table n m K)
    (θ : K) (v : Fin n) (f : Word m → K) :
    avg S (shift S A α θ) v f = f (A v) + θ * change S A α v f := by
  have hp := avg_point ha v f
  unfold avg at hp
  simp only [avg, shift, change, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expect_shift (ha : ∀ v, A v ∈ S v) (α : Table n m K) (θ : K) (F : Table n m K) :
    expect S (shift S A α θ) F = eval A F + θ * gain S A α F := by
  simp only [expect, eval, gain, avg_shift ha, Finset.sum_add_distrib, Finset.mul_sum]

theorem admissible_shift (ha : Feasible W S A) (rows : ValidRows W R)
    (steps : Moves W S R A α) :
    ∃ θ : K, 0 < θ ∧ Admissible W S R (shift S A α θ) := by
  obtain ⟨δ, hd, gates⟩ := small_step Finset.univ (fun _ : Fin n => (1 : K))
    (fun v => -∑ X ∈ S v, α v X) (by intro v _; simp)
  obtain ⟨ε, he, live⟩ := small_step R (fun r => eval A (rowScore r) - (1 : K))
    (fun r => gain S A α (rowScore r)) (fun r hr =>
      ⟨sub_nonneg.mpr (row_valid (rows.2 r hr) ha.2), fun h => steps.row r hr (sub_eq_zero.mp h)⟩)
  let θ := min δ ε
  have hp : 0 < θ := lt_min hd he
  refine ⟨θ, hp, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v X hx
    have hm := gates θ hp.le (min_le_left _ _) v (Finset.mem_univ _)
    rw [mul_neg, ← sub_eq_add_neg] at hm
    exact add_nonneg (mul_nonneg hp.le (steps.nonneg v X hx))
      (mul_nonneg hm ((local_point ha).nonneg v X hx))
  · intro v
    simpa [avg, change] using avg_shift ha.1 α θ v (fun _ => (1 : K))
  · intro p
    have same := steps.agree p
    unfold drift at same
    simp only [mean, avg_shift ha.1, same, ha.2 p]
  · intro r hr
    rw [expect_shift ha.1]
    have := live θ hp.le (min_le_right _ _) r hr
    linarith

theorem gain_nonpos (exact : Exact W S F R B) (ha : Feasible W S A)
    (opt : ∀ C, Feasible W S C → eval C F ≤ eval A F) (steps : Moves W S R A α) :
    gain S A α F ≤ 0 := by
  obtain ⟨θ, hp, feasible⟩ := admissible_shift ha exact.1 steps
  have h := (exact.2.2 _ feasible).trans (opt B exact.2.1)
  rw [expect_shift ha.1] at h
  by_contra! p
  exact h.not_gt (lt_add_of_pos_right _ (mul_pos hp p))

theorem sum_bounds_nonpos (h : Approx W S F) (ha : Feasible W S A)
    (opt : ∀ C, Feasible W S C → eval C F ≤ eval A F) (c : Fin n → K)
    (given : ∀ R, ValidRows W R → ∃ α, Moves W S R A α ∧ ∀ v, c v ≤ change S A α v (F v)) :
    ∑ v, c v ≤ 0 := by
  obtain ⟨R, B, exact⟩ := exact_of_perturbations h
  obtain ⟨α, steps, bounds⟩ := given R exact.1
  exact (Finset.sum_le_sum (fun v _ => bounds v)).trans (gain_nonpos exact ha opt steps)

end TriangleFree.Dual
