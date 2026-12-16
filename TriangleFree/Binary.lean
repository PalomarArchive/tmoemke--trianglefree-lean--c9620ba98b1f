-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Rational directions in a finite binary family. Coordinates are edge identifiers. -/
namespace TriangleFree

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Vec (m : ℕ) := Fin m → ℚ
variable {m : ℕ}

def bit (b : Bool) : ℚ := if b then 1 else 0
def diff (M N : Word m) : Vec m := fun e => bit (N e) - bit (M e)
def sign (M : Word m) : Vec m := fun e => if M e then -1 else 1
def dist (M N : Word m) : ℕ := ∑ e, if M e = N e then 0 else 1
def dot (w y : Vec m) : ℚ := ∑ e, w e * y e
def value (w : Vec m) (N : Word m) : ℚ := ∑ e, w e * bit (N e)
def ray (M N : Word m) : Vec m := fun e => diff M N e / dist M N

theorem sign_diff (M N : Word m) (e : Fin m) :
    sign M e * diff M N e = if M e = N e then 0 else 1 := by
  unfold sign diff bit
  cases M e <;> cases N e <;> simp

theorem diff_zero_iff (M N : Word m) (e : Fin m) :
    diff M N e = 0 ↔ M e = N e := by
  unfold diff bit
  cases M e <;> cases N e <;> simp

theorem dist_zero_iff (M N : Word m) : dist M N = 0 ↔ M = N := by
  simp [dist, funext_iff]

theorem dist_pos {M N : Word m} (h : M ≠ N) : (0 : ℚ) < dist M N := by
  exact_mod_cast Nat.pos_of_ne_zero (mt (dist_zero_iff M N).mp h)

theorem dot_diff (w : Vec m) (M N : Word m) :
    dot w (diff M N) = value w N - value w M := by
  simp [dot, diff, value, mul_sub, Finset.sum_sub_distrib]

theorem mass_diff (M N : Word m) : dot (sign M) (diff M N) = dist M N := by
  simp [dot, sign_diff, dist, apply_ite Nat.cast]

theorem dot_ray (w : Vec m) (M N : Word m) :
    dot w (ray M N) = dot w (diff M N) / dist M N := by
  simp [dot, ray, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem mass_ray {M N : Word m} (h : M ≠ N) : dot (sign M) (ray M N) = 1 := by
  rw [dot_ray, mass_diff, div_self (dist_pos h).ne']

/-- The target predicate for one improving move. -/
def Step (S : Finset (Word m)) (w : Vec m) (M N : Word m) : Prop :=
  N ∈ S ∧ value w M < value w N ∧ ∀ Z ∈ S,
    (value w Z - value w M) * dist M N ≤ (value w N - value w M) * dist M Z

def Best (S : Finset (Word m)) (w : Vec m) (M : Word m) : Prop :=
  M ∈ S ∧ ∀ Z ∈ S, value w Z ≤ value w M

/-- S is a specification. It is not the list of columns supplied to a solver. -/
def mix (S : Finset (Word m)) (M : Word m) (t : Word m → ℚ) : Vec m :=
  fun i => ∑ N ∈ S, t N * diff M N i

def InCone (S : Finset (Word m)) (M : Word m) (y : Vec m) : Prop :=
  ∃ t : Word m → ℚ, (∀ N ∈ S, 0 ≤ t N) ∧ y = mix S M t

theorem dot_mix (S : Finset (Word m)) (M : Word m) (w : Vec m) (t : Word m → ℚ) :
    dot w (mix S M t) = ∑ N ∈ S, t N * dot w (diff M N) := by
  simp only [dot, mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem ray_mem {S : Finset (Word m)} {N : Word m} (M : Word m) (hN : N ∈ S) :
    InCone S M (ray M N) := by
  refine ⟨fun Z => if Z = N then (dist M N : ℚ)⁻¹ else 0, ?_, ?_⟩
  · intro Z _
    dsimp only
    split <;> positivity
  · funext i
    simp [ray, mix, hN, div_eq_mul_inv, mul_comm]

end TriangleFree
