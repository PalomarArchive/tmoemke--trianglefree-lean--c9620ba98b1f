-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Outer
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Exact length of the graph input, including a one-bit task selector.
Vertex labels are unary. The binary cost of each reduced weight is counted
with the same convention as in `TriangleFree.weightBits`, where the
numerator zero is assigned one digit. -/
namespace BitMatch.Outer
open TriangleFree Turing.MultiTapeTM

variable {n m : ℕ} (G : Graph n m) (w : Vec m) (mode : Bool)

theorem input_length :
    (mode :: Raw.pack (input G w)).length = 2 * n + 3 +
      ∑ i, (8 * (G.edge i).1.val + 4 * (G.edge i).2.val +
        4 * (w i).num.natAbs.size + 2 * (w i).den.size + 13) := by
  simp only [List.length_cons, Raw.pack, input, Raw.inputEnc, length_encProd, encUnary_apply,
    List.length_replicate, length_encList, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    length_encRat]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

private theorem size_log (x : ℕ) (h : x ≠ 0) : x.size = x.log2 + 1 := by
  exact Nat.le_antisymm (Nat.size_le.mpr ((Nat.log2_lt h).mp (Nat.lt_succ_self _)))
    ((Nat.log2_lt h).mpr (Nat.size_le.mp le_rfl))

private theorem weight_cost (q : ℚ) :
    2 * ratBits q + 3 ≤ 4 * q.num.natAbs.size + 2 * q.den.size + 7 ∧
    4 * q.num.natAbs.size + 2 * q.den.size + 7 ≤ 4 * ratBits q + 1 := by
  rw [size_log _ q.den_pos.ne', ratBits]
  by_cases h : q.num.natAbs = 0
  · rw [h, Nat.size_zero, Nat.log2_zero]
    omega
  · rw [size_log _ h]
    omega

theorem input_length_bounds :
    2 * (n + m + weightBits w) + 3 ≤ (mode :: Raw.pack (input G w)).length ∧
    (mode :: Raw.pack (input G w)).length ≤ 2 * n + 3 + 12 * n * m + 4 * weightBits w := by
  let cost := fun i : Fin m => 8 * (G.edge i).1.val + 4 * (G.edge i).2.val +
    4 * (w i).num.natAbs.size + 2 * (w i).den.size + 13
  have lo : (∑ i, (2 + 2 * ratBits (w i))) ≤ ∑ i, cost i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := (weight_cost (w i)).1
    unfold cost
    omega
  have hi : (∑ i, cost i) ≤ ∑ i, (12 * n + 4 * ratBits (w i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have e : (G.edge i).1.val < (G.edge i).2.val := G.ordered i
    have := (weight_cost (w i)).2
    unfold cost
    omega
  rw [input_length, weightBits_eq_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at lo hi
  rw [Nat.mul_comm m n] at hi
  rw [Nat.mul_assoc 12 n m]
  unfold cost at lo hi
  omega

theorem input_length_le :
    (mode :: Raw.pack (input G w)).length ≤ 3 * (n + m + weightBits w + 1)^2 := by
  apply (input_length_bounds G w mode).2.trans
  nlinarith [two_mul_le_add_sq n m]

theorem input_cost_le (c d : ℕ) :
    c * ((mode :: Raw.pack (input G w)).length + 1)^d ≤
      c * 4^d * (n + m + weightBits w + 1)^(2*d) := by
  have h : (mode :: Raw.pack (input G w)).length + 1 ≤
      4 * (n + m + weightBits w + 1)^2 := by
    have := input_length_le G w mode
    have : 0 < (n + m + weightBits w + 1)^2 := by positivity
    omega
  rw [pow_mul, mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- The same finite machine and constants work on all strings with the
raw length bound and on encoded graphs with the combinatorial size bound. -/
theorem tidy_input {f : List Bool → List Bool} (h : RationalLP.TidyPolyTime f) :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      (∀ bits : List Bool, tm.ComputesTidilyInTimeAndSpace bits (f bits)
        (C * (bits.length + 1)^D) (C * (bits.length + 1)^D)) ∧
      (∀ {n m : ℕ} (G : Graph n m) (w : Vec m) (mode : Bool),
        let bits := mode :: Raw.pack (input G w)
        tm.ComputesTidilyInTimeAndSpace bits (f bits)
          (C * (n + m + weightBits w + 1)^D) (C * (n + m + weightBits w + 1)^D)) := by
  obtain ⟨c,d,k,Q,hQ,tm,run⟩ := h
  refine ⟨k,c*4^d,2*d,Q,hQ,tm,?_,?_⟩
  · intro bits
    have hbound : c * (bits.length+1)^d ≤ c * 4^d * (bits.length+1)^(2*d) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right c (by positivity))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    exact (run bits).mono hbound hbound
  · intro n m G w mode
    have hbound := input_cost_le G w mode c d
    exact (run (mode :: Raw.pack (input G w))).mono hbound hbound

end BitMatch.Outer
