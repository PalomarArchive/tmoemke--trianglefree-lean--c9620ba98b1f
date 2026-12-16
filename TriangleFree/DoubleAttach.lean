-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleRestrict
public import TriangleFree.DoubleKernel

@[expose] public section

/-! Extend each atom by a conditional answer. The new bag has its required
law, and no existing bag changes its distribution. -/
namespace TriangleFree.Query
open Finset
open scoped Classical
variable {V A Ω : Type} [DecidableEq V] [DecidableEq A] [Fintype A] [Fintype Ω]
    {k : ℕ} {P : Law V A k} {q : Ω → ℚ} {Y : Ω → V → A}

omit [DecidableEq A] [Fintype A] in
theorem same_out {B : Finset V} {v : V} (hv : v ∉ B) (f g : V → A) (a : A) :
    SameOn B (Function.update f v a) g ↔ SameOn B f g := by
  constructor
  · exact fun h x hx => (same_update hv f a x hx).symm.trans (h x hx)
  · exact fun h x hx => (same_update hv f a x hx).trans (h x hx)

omit [DecidableEq A] [Fintype A] in
theorem same_in {B : Finset V} {v : V} (hv : v ∉ B) (f g : V → A) (a : A) :
    SameOn (insert v B) (Function.update f v a) g ↔ a = g v ∧ SameOn B f g := by
  rw [← same_out hv f g a]
  simp [SameOn]

abbrev updated (Y : Ω → V → A) (v : V) (x : Ω × A) : V → A :=
  Function.update (Y x.1) v x.2

def multiplied (P : Law V A k) (fallback : A) (B : Finset V) (v : V)
    (q : Ω → ℚ) (Y : Ω → V → A) (x : Ω × A) : ℚ :=
  q x.1 * P.kernel fallback v B (Y x.1) x.2

theorem Realizes.keep (fallback : A) {B C : Finset V} {v : V}
    (size : B.card < k) (fresh : v ∉ C) (h : Realizes P q Y C) :
    Realizes P (multiplied P fallback B v q Y) (updated Y v) C := by
  intro f
  rw [← h f, marg, marg, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro o _
  by_cases eq : SameOn C (Y o) f
  · simp only [updated, same_out fresh, eq, ↓reduceIte, multiplied, ← mul_sum,
      P.kernel_sum fallback v size, mul_one]
  · simp [updated, same_out fresh, eq]

theorem Realizes.add_bag (fallback : A) {B : Finset V} {v : V}
    (size : B.card < k) (fresh : v ∉ B) (h : Realizes P q Y B) :
    Realizes P (multiplied P fallback B v q Y) (updated Y v) (insert v B) := by
  intro f
  rw [stamp_insert, ← P.mass_kernel fallback v size, ← h f, marg, marg,
    Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro o _
  by_cases eq : SameOn B (Y o) f
  · simp [updated, same_in fresh, eq, multiplied, P.kernel_same fallback v eq]
  · simp [updated, same_in fresh, eq]

end TriangleFree.Query
