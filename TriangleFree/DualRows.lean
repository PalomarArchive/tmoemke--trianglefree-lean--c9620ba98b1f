-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Valuation
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The two ends of a wire are paired by an involution. Gates may be
padded to a common arity using fixed points, which no parity row tests.
Rows are finite sets of tests, so there are only finitely many families. -/
namespace TriangleFree.Dual

abbrev Port (n m : ℕ) := Fin n × Fin m
abbrev Assignment (n m : ℕ) := Fin n → Word m
abbrev Domain (n m : ℕ) := Fin n → Finset (Word m)
abbrev Table (n m : ℕ) (K : Type*) := Fin n → Word m → K
abbrev Test (n m : ℕ) := Fin n × Finset (Fin m) × Bool
abbrev Row (n m : ℕ) := Finset (Test n m)
abbrev Family (n m : ℕ) := Finset (Row n m)

variable {n m : ℕ} {K : Type*}

structure Wires (n m : ℕ) where
  rev : Port n m → Port n m
  inv : Function.Involutive rev

def Agrees (W : Wires n m) (A : Assignment n m) : Prop :=
  ∀ p : Port n m, A p.1 p.2 = A (W.rev p).1 (W.rev p).2

def Feasible (W : Wires n m) (S : Domain n m) (A : Assignment n m) : Prop :=
  (∀ v, A v ∈ S v) ∧ Agrees W A

def bias (t : Test n m) : ZMod 2 := if t.2.2 then 1 else 0

def parity (T : Finset (Fin m)) (X : Word m) : ZMod 2 :=
  ∑ i ∈ T, if X i then 1 else 0

def result (t : Test n m) (X : Word m) : ZMod 2 :=
  bias t + parity t.2.1 X

def cover (r : Row n m) (p : Port n m) : ℕ :=
  ∑ t ∈ r, if p.1 = t.1 ∧ p.2 ∈ t.2.1 then 1 else 0

/-- Pairwise disjointness, testing both ends of a wire or neither, and odd bias. -/
structure IsRow (W : Wires n m) (r : Row n m) : Prop where
  disjoint : ∀ p, cover r p ≤ 1
  paired : ∀ p, cover r p = cover r (W.rev p)
  unused : ∀ p, W.rev p = p → cover r p = 0
  odd : ∑ t ∈ r, bias t = 1

def Laminar (R : Family n m) : Prop :=
  ∀ r ∈ R, ∀ t ∈ r, ∀ s ∈ R, ∀ u ∈ s, t.1 = u.1 →
    t.2.1 ⊆ u.2.1 ∨ u.2.1 ⊆ t.2.1 ∨ Disjoint t.2.1 u.2.1

def ValidRows (W : Wires n m) (R : Family n m) : Prop :=
  Laminar R ∧ ∀ r ∈ R, IsRow W r

theorem sum_tests [Semiring K] (r : Row n m) (b : Port n m → K) :
    ∑ t ∈ r, ∑ i ∈ t.2.1, b (t.1, i) =
    ∑ p : Port n m, (cover r p : K) * b p := by
  simp only [cover, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, ite_and]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_mem]

theorem row_odd {W : Wires n m} {r : Row n m} {A : Assignment n m}
    (hr : IsRow W r) (ha : Agrees W A) :
    ∑ t ∈ r, result t (A t.1) = 1 := by
  let b : Port n m → ZMod 2 := fun p => if A p.1 p.2 then 1 else 0
  simp only [result, Finset.sum_add_distrib, hr.odd]
  change 1 + (∑ t ∈ r, ∑ i ∈ t.2.1, b (t.1, i)) = 1
  rw [sum_tests, add_eq_left]
  refine Finset.sum_ninvolution W.rev ?_ ?_ (fun _ => Finset.mem_univ _) W.inv
  · intro p
    have eq : b p = b (W.rev p) := by simp only [b, ha p]
    rw [hr.paired p, eq]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · intro p h he
    exact h (by rw [hr.unused p he, Nat.cast_zero, zero_mul])

theorem result_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x

theorem row_has_one {W : Wires n m} {r : Row n m} {A : Assignment n m}
    (hr : IsRow W r) (ha : Agrees W A) :
    ∃ t ∈ r, result t (A t.1) = 1 := by
  by_contra! h
  have hz : ∑ t ∈ r, result t (A t.1) = 0 := Finset.sum_eq_zero fun t ht =>
    (result_zero_or_one _).resolve_right (h t ht)
  exact zero_ne_one (hz.symm.trans (row_odd hr ha))

/-- The sum over all tests of any antisymmetric wire quantity is zero. -/
theorem sum_tests_cancel [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Wires n m} {r : Row n m} (hr : IsRow W r) (b : Port n m → K)
    (anti : ∀ p, b (W.rev p) = -b p) :
    ∑ t ∈ r, ∑ i ∈ t.2.1, b (t.1, i) = 0 := by
  rw [sum_tests]
  refine Finset.sum_ninvolution W.rev ?_ ?_ (fun _ => Finset.mem_univ _) W.inv
  · intro p
    rw [hr.paired p, anti, mul_neg, add_neg_cancel]
  · intro p h he
    exact h (by rw [hr.unused p he, Nat.cast_zero, zero_mul])

end TriangleFree.Dual
