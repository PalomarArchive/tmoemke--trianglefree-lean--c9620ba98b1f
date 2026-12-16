-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleLayout

@[expose] public section

/-! The value of the kernel at a separator of mass zero is arbitrary.
Every one-question extension of such a separator has zero mass. -/
namespace TriangleFree.Query.Law

open Finset
variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
    {k : ℕ} (P : Law V A k) (fallback : A) (v : V) {B : Finset V}

def kernel (B : Finset V) (f : V → A) (a : A) : ℚ :=
  if P.mass (stamp B f) = 0 then (if a = fallback then 1 else 0)
  else P.mass (insert (v,a) (stamp B f)) / P.mass (stamp B f)

theorem kernel_nonneg (size : B.card < k) (f : V → A) (a : A) :
    0 ≤ P.kernel fallback v B f a := by
  have lt : (stamp B f).card < k := by simpa
  unfold kernel
  split
  · split <;> norm_num
  · exact div_nonneg (P.nonneg _ ((card_insert_le _ _).trans lt)) (P.nonneg _ lt.le)

theorem kernel_sum (size : B.card < k) (f : V → A) :
    (∑ a, P.kernel fallback v B f a) = 1 := by
  by_cases hz : P.mass (stamp B f) = 0
  · simp [kernel,hz]
  · simp only [kernel, hz, ↓reduceIte, div_eq_mul_inv, ← sum_mul,
      P.step (stamp B f) (by simpa) v, mul_inv_cancel₀ hz]

theorem mass_kernel (size : B.card < k) (f : V → A) (a : A) :
    P.mass (stamp B f) * P.kernel fallback v B f a = P.mass (insert (v,a) (stamp B f)) := by
  have lt : (stamp B f).card < k := by simpa
  unfold kernel
  split
  next hz =>
    rw [hz, zero_mul]
    have nonneg (b : A) (_ : b ∈ univ) : 0 ≤ P.mass (insert (v,b) (stamp B f)) :=
      P.nonneg _ ((card_insert_le _ _).trans lt)
    refine le_antisymm (nonneg a (mem_univ _)) ?_
    have le := single_le_sum (f := fun b => P.mass (insert (v,b) (stamp B f)))
      nonneg (mem_univ a)
    rwa [P.step _ lt v, hz] at le
  next ne => exact mul_div_cancel₀ _ ne

theorem kernel_same {f g : V → A} (h : SameOn B f g) (a : A) :
    P.kernel fallback v B f a = P.kernel fallback v B g a := by
  rw [kernel, kernel, h.stamp_eq]

end TriangleFree.Query.Law
