-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! A homogeneous integral system with more columns than rows admits a
solution with a nonzero reduction modulo two. -/
namespace TriangleFree

theorem primitive_kernel {V E : Type*} [Fintype V] [Fintype E] (A : V → E → ℤ)
    (less : Fintype.card V < Fintype.card E) :
    ∃ z : E → ℤ, (∀ v, ∑ e, A v e * z e = 0) ∧ ∃ e, Odd (z e) := by
  classical
  let L : (E → ℤ) →ₗ[ℤ] (V → ℤ) :=
    { toFun := fun x v => ∑ e, A v e * x e
      map_add' := by
        intro x y
        funext v
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext v
        simp [Finset.mul_sum, mul_left_comm] }
  have ne : L.ker ≠ ⊥ := by
    intro eq
    have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq)
    rw [Module.finrank_pi, Module.finrank_pi] at le
    exact less.not_ge le
  obtain ⟨x, hx, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  -- Minimize the absolute value of a specified nonzero coordinate.
  let P (n : ℕ) := ∃ y : E → ℤ, L y = 0 ∧ y i ≠ 0 ∧ (y i).natAbs = n
  have witness : ∃ n, P n := ⟨_, x, LinearMap.mem_ker.mp hx, hi, rfl⟩
  obtain ⟨z,hz,zi,least⟩ := Nat.find_spec witness
  refine ⟨z, fun v => congrFun hz v, ?_⟩
  by_contra! h
  have he (e : E) : Even (z e) := Int.not_odd_iff_even.mp (h e)
  choose y hy using he
  have eq : z = y + y := funext hy
  have ly : L y = 0 := by
    rw [eq, map_add] at hz
    funext v
    have hv := congrFun hz v
    simp only [Pi.add_apply, Pi.zero_apply] at hv ⊢
    omega
  have abs : (z i).natAbs = 2 * (y i).natAbs := by
    rw [hy, ← two_mul, Int.natAbs_mul]
    rfl
  have pos := Int.natAbs_pos.mpr zi
  have yi : y i ≠ 0 := Int.natAbs_pos.mp (by omega)
  have bound := Nat.find_min' witness (show P (y i).natAbs from ⟨y, ly, yi, rfl⟩)
  omega

end TriangleFree
