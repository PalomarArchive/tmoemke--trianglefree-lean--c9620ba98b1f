-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Dual

@[expose] public section

/-! Section 3.3. We index coordinates by a local observation and a sign test
on its answer. The observations need only pairwise laws and consistent
first moments against each answer. No global distribution is assumed.
At a large parity gate the norm is defined for all sets of terminals,
even if only the singleton sets have a direct probabilistic interpretation. -/
namespace TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m}

/-- C indexes bounded observations and Ω their possible answers. The joint
mass joint c d x y is for observing x at c and y at d. The moment of p at
(d,y) is the expected signal on p times the indicator for this answer.
For each visible port, any observation containing it must give that moment. -/
structure Observations (W : Wires n m) (C Ω : Type*) [Fintype Ω] where
  visible : C → Finset (Port n m)
  signal : C → Ω → Port n m → ℚ
  mass : C → Ω → ℚ
  joint : C → C → Ω → Ω → ℚ
  moment : Port n m → C → Ω → ℚ
  nonneg : ∀ c x, 0 ≤ mass c x
  unit : ∀ c, ∑ x, mass c x = 1
  joint_nonneg : ∀ c d x y, 0 ≤ joint c d x y
  marginal : ∀ c d x, ∑ y, joint c d x y = mass c x
  consistent : ∀ c d y p, p ∈ visible c →
    moment p d y = ∑ x, joint c d x y * signal c x p
  self : ∀ c x p, p ∈ visible c → moment p c x = mass c x * signal c x p
  paired : ∀ p d y, moment (W.rev p) d y = -moment p d y
  balanced : ∀ v d y, ∑ i, moment (v,i) d y = 0

namespace Observations

variable {C Ω : Type*} [Fintype Ω] (P : Observations W C Ω)

abbrev Coord (C Ω : Type*) := C × (Ω → Bool)

def signTest (f : Ω → Bool) (x : Ω) : ℚ := if f x then 1 else -1

def vector (p : Port n m) (z : Coord C Ω) : ℚ :=
  ∑ y, signTest z.2 y * P.moment p z.1 y

theorem vector_anti (p : Port n m) (z : Coord C Ω) :
    P.vector (W.rev p) z = -P.vector p z := by
  simp only [vector, P.paired, mul_neg, Finset.sum_neg_distrib]

theorem vector_sum (v : Fin n) (z : Coord C Ω) :
    ∑ i, P.vector (v,i) z = 0 := by
  unfold vector
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, P.balanced, mul_zero, Finset.sum_const_zero]

def total (c : C) (v : Fin n) (T : Finset (Fin m)) (x : Ω) : ℚ :=
  ∑ i ∈ T, P.signal c x (v,i)

def sees (c : C) (v : Fin n) (T : Finset (Fin m)) : Prop :=
  ∀ i ∈ T, (v,i) ∈ P.visible c

variable {c : C} {v : Fin n} {T : Finset (Fin m)}

theorem coordinate (seen : P.sees c v T) (z : Coord C Ω) :
    ∑ i ∈ T, P.vector (v,i) z =
    ∑ y, ∑ x, signTest z.2 y * (P.joint c z.1 x y * P.total c v T x) := by
  unfold vector
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have eq : ∑ i ∈ T, P.moment (v,i) z.1 y =
      ∑ i ∈ T, ∑ x, P.joint c z.1 x y * P.signal c x (v,i) :=
    Finset.sum_congr rfl fun i hi => P.consistent c _ _ _ (seen i hi)
  rw [eq, Finset.sum_comm]
  simp only [total, Finset.mul_sum]

theorem coordinate_le (seen : P.sees c v T) (z : Coord C Ω) :
    |∑ i ∈ T, P.vector (v,i) z| ≤ ∑ x, P.mass c x * |P.total c v T x| := by
  rw [P.coordinate seen, Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← P.marginal c z.1 x, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  have one : |signTest z.2 y| = 1 := by unfold signTest; split <;> simp
  rw [abs_mul, one, one_mul, abs_mul, abs_of_nonneg (P.joint_nonneg _ _ _ _)]

theorem coordinate_hit (seen : P.sees c v T) :
    ∃ z : Coord C Ω, |∑ i ∈ T, P.vector (v,i) z| = ∑ x, P.mass c x * |P.total c v T x| := by
  let f : Ω → Bool := fun x => decide (0 ≤ P.total c v T x)
  refine ⟨(c,f), ?_⟩
  have hit (x : Ω) : signTest f x * P.total c v T x = |P.total c v T x| := by
    by_cases h : 0 ≤ P.total c v T x
    · simp [signTest, f, h, abs_of_nonneg]
    · simp [signTest, f, h, abs_of_nonpos (le_of_not_ge h)]
  have he (x : Ω) : ∑ i ∈ T, P.moment (v,i) c x = P.mass c x * P.total c v T x := by
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => P.self c x _ (seen i hi)
  have he' : ∑ i ∈ T, P.vector (v,i) (c,f) = ∑ x, P.mass c x * |P.total c v T x| := by
    unfold vector
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, he, mul_left_comm, hit]
  rw [he', abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg c x) (abs_nonneg _))]

variable [Fintype C] [Nonempty C] [DecidableEq Ω]

/-- The infinity norm over the finite coordinate set. -/
def length (v : Fin n) (T : Finset (Fin m)) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun z => |∑ i ∈ T, P.vector (v,i) z|

theorem rates : VectorRates W P.vector P.length := by
  refine ⟨P.vector_anti, ?_, ?_⟩
  · intro v T d
    exact Finset.le_sup' (fun z => |∑ i ∈ T, P.vector (v,i) z|) (Finset.mem_univ d)
  · intro v T
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun z => |∑ i ∈ T, P.vector (v,i) z|)
    exact ⟨d, hd⟩

theorem length_eq (seen : P.sees c v T) :
    P.length v T = ∑ x, P.mass c x * |P.total c v T x| := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun d _ => P.coordinate_le seen d
  · obtain ⟨d, hd⟩ := P.coordinate_hit seen
    rw [← hd]
    exact P.rates.dominates v T d

/-- Average outcome-specific conic masses at a gate whose ports are all
read in one observation. Zero-probability answers need no valid data. -/
theorem average_masses (seen : ∀ i, (v,i) ∈ P.visible c)
    (M : Word m) (S : Finset (Word m)) (F : Word m → ℚ) (L : Finset (Finset (Fin m)))
    (μ : Ω → Word m → ℚ) (cost : Ω → ℚ)
    (positive : ∀ x, 0 < P.mass c x → ∀ X ∈ S, 0 ≤ μ x X)
    (counts : ∀ x, 0 < P.mass c x → ∀ T ∈ L,
      ∑ X ∈ S, μ x X * marked T M X = |P.total c v T x|)
    (lower : ∀ x, 0 < P.mass c x → cost x ≤ ∑ X ∈ S, μ x X * (F X - F M)) :
    ∃ ν : Word m → ℚ, (∀ X ∈ S, 0 ≤ ν X) ∧
      (∀ T ∈ L, ∑ X ∈ S, ν X * marked T M X = P.length v T) ∧
      ∑ x, P.mass c x * cost x ≤ ∑ X ∈ S, ν X * (F X - F M) := by
  let ν (X : Word m) := ∑ x, P.mass c x * μ x X
  have swap (f : Word m → ℚ) :
      ∑ X ∈ S, ν X * f X = ∑ x, P.mass c x * ∑ X ∈ S, μ x X * f X := by
    simp only [ν, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro X hX
    apply Finset.sum_nonneg
    intro x _
    rcases (P.nonneg c x).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · exact mul_nonneg hp.le (positive x hp X hX)
  · intro T ht
    rw [swap, P.length_eq (c := c) (fun i _ => seen i)]
    apply Finset.sum_congr rfl
    intro x _
    rcases (P.nonneg c x).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    · rw [counts x hp T ht]
  · rw [swap]
    apply Finset.sum_le_sum
    intro x _
    rcases (P.nonneg c x).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (lower x hp) hp.le

end Observations
end TriangleFree.Dual
