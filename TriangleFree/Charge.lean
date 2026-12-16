-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ZeroFee
public import TriangleFree.FirstSweep
public import TriangleFree.FirstShadow
public import TriangleFree.Adjusted
public import TriangleFree.Many

@[expose] public section

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

/-- The charge belongs to the new row. The additional skew prices
act only on surviving wires. -/
structure Paid (σ : Port n m → ℝ) (fee : ℝ) : Prop where
  pos : 0 < fee
  skew : ∀ p, σ (W.rev p) = -σ p
  frozen : ∀ i, σ (B.C.left i) = 0 ∧ σ (B.C.right i) = 0
  keep : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (B.current v)

theorem price_segment {Z : Assignment n m} (feas : Feasible W S Z) (few : B.Fewest) :
    ∃ t, (B.sweep B.no_return).Segment B.dom B.score B.current t :=
  (B.sweep B.no_return).first_event (B.sweep_starts B.no_return)
    (B.sweep_root B.no_return)
    (B.shadow _ rfl B.slot_left B.ordinary_zero feas) B.exchange B.peak
    (B.sweep_safe B.no_return (B.no_hit few))

theorem sweep_adjusted (t : ℝ) (v : Fin n) :
    B.adjusted (t • B.ordinary) t v =
      motion (B.score v) ((B.sweep B.no_return).prices v) t := by
  rw [B.sweep_prices]
  funext X
  simp only [adjusted, adjust, motion, pay, CycleOdd.Trace.firstPrice, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_add, mul_ite, mul_one, mul_zero, ← mul_assoc]

theorem initial_charge {Z : Assignment n m} (feas : Feasible W S Z) (few : B.Fewest) :
    ∃ σ fee, B.Paid σ fee := by
  obtain ⟨t, seg⟩ := B.price_segment feas few
  refine ⟨t • B.ordinary,t,seg.positive,?_,?_,?_⟩
  · intro p
    simp [B.ordinary_skew B.no_return]
  · intro i
    simp [(B.ordinary_zero i).1,(B.ordinary_zero i).2]
  · intro v
    rw [B.sweep_adjusted]
    exact seg.keep t seg.positive.le le_rfl v

end TriangleFree.Search.FirstCycle
