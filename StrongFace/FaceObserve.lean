-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceSign
public import StrongFace.FaceRound

/-!
# Rounding by binary observations on the original real objective

For an integer matrix C, row i represents a coordinate of the current
objective by the linear form given by C i. Every branch in the rounding
algorithm can be executed by asking for the sign of one integer linear
form on the original input. We bound its coefficients and the number
of observations even for inconsistent answers.
-/

@[expose] public section
namespace StrongFace
variable {m : ℕ}

namespace Observe
open SignPlan

def times (j : ℤ) (x : Z m) : Z m := fun i => j * x i

def magnitude (x : Z m) : SignPlan m (Z m) :=
  .ask x fun b => .ret (if b then x else -x)

def largest (C : Mat m) : List (Fin m) → SignPlan m (Z m)
  | [] => .ret 0
  | i :: is => (largest C is).bind fun t =>
    (magnitude (C i)).bind fun x =>
    .ask (t-x) fun b => .ret (if b then t else x)

def digits : ℕ → Z m → Z m → SignPlan m ℤ
  | 0, _, _ => .ret 0
  | k+1, H, a => (digits k (times 2 H) a).bind fun u =>
    let j := 2*u
    .ask (a - times (j+1) H) fun b => .ret (if b then j+1 else j)

def one (H : Z m) (L : ℤ) (x : Z m) : SignPlan m ℤ :=
  .ask x fun b =>
    let z := if b then x else -x
    (digits (L.natAbs.log2+1) H (times L z)).bind fun j =>
    .ret (if b then j else -j)

def collect (f : Fin m → SignPlan m ℤ) : List (Fin m) → SignPlan m (Z m)
  | [] => .ret 0
  | i :: is => (f i).bind fun j =>
    (collect f is).bind fun t => .ret (fun a => if a = i then j else t a)

end Observe
open Observe

/-- Determine whether the objective is zero, and otherwise round it. -/
def observePlan (C : Mat m) (L : ℤ) : SignPlan m (Option (Z m)) :=
  (largest C (List.ofFn id)).bind fun H =>
    .ask (-H) fun zero =>
      if zero then .ret none else
        (collect (fun i => one H L (C i)) (List.ofFn id)).bind fun v => .ret (some v)

def observe (ask : Z m → Bool) (C : Mat m) (L : ℤ) : Option (Z m) :=
  SignPlan.run ask (observePlan C L)

namespace Observe
open SignPlan

variable (w : R m)

private theorem val_times (j : ℤ) (x : Z m) :
    val w (times j x) = (j : ℝ) * val w x := by
  simp only [val, times, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem val_neg (x : Z m) : val w (-x) = -val w x := by
  simp [val, Finset.sum_neg_distrib]

private theorem val_sub (x y : Z m) : val w (x-y) = val w x - val w y := by
  simp [val, mul_sub, Finset.sum_sub_distrib]

private theorem magnitude_spec (x : Z m) :
    val w (run (signOracle w) (magnitude x)) = |val w x| := by
  simp only [magnitude, run, signOracle, decide_eq_true_eq]
  split <;> rename_i h
  · exact (abs_of_nonneg h).symm
  · rw [val_neg, abs_of_neg (not_le.mp h)]

private theorem larger_spec (t x : Z m) :
    val w (if signOracle w (t-x) then t else x) = max (val w x) (val w t) := by
  simp only [signOracle, decide_eq_true_eq, val_sub, sub_nonneg]
  split <;> rename_i h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (not_le.mp h).le).symm

theorem largest_spec (C : Mat m) (is : List (Fin m)) :
    val w (run (signOracle w) (largest C is)) =
      (scaleScan (is.map fun i => val w (C i))).1 := by
  induction is with
  | nil => simp [largest, run, val, scaleScan]
  | cons i is ih =>
    rw [largest, run_bind, run_bind, run, run, larger_spec, magnitude_spec, ih,
      List.map_cons, scaleScan]

theorem digits_spec (k : ℕ) (H a : Z m) :
    run (signOracle w) (digits k H a) = (digitSearch k (val w H) (val w a)).1 := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    rw [digits, run_bind, ih, val_times, Int.cast_ofNat, digitSearch]
    simp only [run, signOracle, decide_eq_true_eq, val_sub, sub_nonneg, val_times]

theorem one_spec (H : Z m) (L : ℤ) (x : Z m) :
    run (signOracle w) (one H L x) = (roundOne (val w H) L (val w x)).1 := by
  rw [one, run, run_bind, digits_spec, run, val_times]
  simp only [signOracle, decide_eq_true_eq, roundOne]
  by_cases hx : 0 ≤ val w x
  · simp [hx, not_lt.mpr hx, abs_of_nonneg hx]
  · simp [hx, not_le.mp hx, abs_of_neg (not_le.mp hx), val_neg]

theorem collect_spec (oracle : Z m → Bool) (f : Fin m → SignPlan m ℤ)
    (is : List (Fin m)) {i : Fin m} (hi : i ∈ is) :
    run oracle (collect f is) i = run oracle (f i) := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    rw [collect, run_bind, run_bind, run]
    split <;> rename_i h
    · rw [h]
    · exact ih ((List.mem_cons.mp hi).resolve_left h)

end Observe

private theorem scan_zero (xs : List ℝ) (hz : ∀ x ∈ xs, x = 0) : (scaleScan xs).1 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scaleScan]
    simp only [hz x List.mem_cons_self, abs_zero,
      ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)), max_self]

open SignPlan

theorem observe_spec (w : R m) (C : Mat m) (L : ℤ) :
    observe (signOracle w) C L =
      if (fun i => val w (C i)) = 0 then none
      else some (roundPrice (fun i => val w (C i)) L) := by
  let c : R m := fun i => val w (C i)
  let H := run (signOracle w) (largest C (List.ofFn id))
  have hv : val w H = roundScale c := by
    unfold H roundScale
    rw [largest_spec, List.map_ofFn]
    rfl
  have hz : signOracle w (-H) = true ↔ c = 0 := by
    rw [signOracle, decide_eq_true_eq, val_neg, hv]
    constructor
    · intro h
      by_contra hn
      linarith [(roundScale_spec hn).1]
    · intro h
      have hh : roundScale c = 0 := by
        apply scan_zero
        intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        rw [h]
        rfl
      rw [hh, neg_zero]
  rw [observe, observePlan, run_bind, run]
  change run (signOracle w) (if signOracle w (-H) then .ret none else
    (collect (fun i => one H L (C i)) (List.ofFn id)).bind fun v => .ret (some v)) =
    if c = 0 then none else some (roundPrice c L)
  rw [if_congr hz rfl rfl]
  split
  · rfl
  rw [run_bind, run]
  apply congrArg some
  funext i
  have hi : i ∈ List.ofFn (id : Fin m → Fin m) := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [collect_spec _ _ _ hi, one_spec, hv]
  rfl

namespace Observe

variable {x H a : Z m} {U A V : ℤ}

private theorem neg_bound (h : Bdd x U) : Bdd (-x) U := by
  intro i
  simpa using h i

private theorem sub_bound {y : Z m} (hx : Bdd x U) (hy : Bdd y V) :
    Bdd (x-y) (U+V) := by
  intro i
  rw [Pi.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (hx i) (hy i))

private theorem times_bound (hx : Bdd x U) {j : ℤ} (hj : 0 ≤ j) :
    Bdd (times j x) (j*U) := by
  intro i
  rw [times, abs_mul, abs_of_nonneg hj]
  exact mul_le_mul_of_nonneg_left (hx i) hj

private theorem magnitude_valid (hx : Bdd x U) (hU : 0 ≤ U) :
    Valid (2*U) 1 (fun t => Bdd t U) (magnitude x) := by
  rw [magnitude, Valid]
  refine ⟨fun i => (hx i).trans (by omega), by decide, fun b => ?_⟩
  rw [Valid]
  cases b
  · exact neg_bound hx
  · exact hx

theorem largest_valid {C : Mat m} (hC : ∀ i j, |C i j| ≤ U) (hU : 0 ≤ U)
    (is : List (Fin m)) :
    Valid (2*U) (2*is.length) (fun t => Bdd t U) (largest C is) := by
  induction is with
  | nil =>
    rw [largest, Valid]
    intro i
    simpa using hU
  | cons i is ih =>
    rw [largest, List.length_cons, Nat.mul_succ]
    refine Valid.bind ih (l := 2) (fun t ht => ?_)
    refine Valid.bind (magnitude_valid (x := C i) (hC i) hU) (l := 1) (fun y hy => ?_)
    rw [Valid]
    have hb := sub_bound ht hy
    refine ⟨by simpa only [two_mul] using hb, by decide, fun b => ?_⟩
    rw [Valid]
    cases b
    · exact hy
    · exact ht

theorem digits_valid (k : ℕ) (hH : Bdd H V) (ha : Bdd a A) (hV : 0 ≤ V) :
    Valid (A+2^k*V) k (fun j => 0 ≤ j ∧ j < 2 ^ k) (digits k H a) := by
  induction k generalizing H V with
  | zero => simp [digits, Valid]
  | succ k ih =>
    have he := ih (times_bound hH (j := 2) (by decide)) (by omega)
    rw [digits, show (A+2^(k+1)*V) = A+2^k*(2*V) by ring]
    refine Valid.bind he (l := 1) (fun j hj => ?_)
    rw [Valid]
    have hk : 2*j+1 ≤ 2^k*2 := by omega
    have hb := sub_bound ha (times_bound hH (j := 2*j+1) (by omega))
    refine ⟨fun i => (hb i).trans ?_, by decide, fun b => ?_⟩
    · rw [← mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hk hV) _
    · rw [Valid, pow_succ]
      split <;> omega

end Observe

namespace Observe

variable {x H : Z m} {L U : ℤ}

private theorem digit_target (hL : 0 < L) :
    (2:ℤ)^(L.natAbs.log2+1) ≤ 2*L := by
  have hn : L.natAbs ≠ 0 := by omega
  have h : (2:ℤ)^L.natAbs.log2 ≤ (L.natAbs : ℤ) := by
    exact_mod_cast Nat.log2_self_le hn
  rw [Int.natCast_natAbs, abs_of_pos hL] at h
  rw [pow_succ]
  omega

theorem one_safe (hx : Bdd x U) (hH : Bdd H U) (hL : 0 < L) (hU : 0 ≤ U) :
    Safe (3*L*U) (L.natAbs.log2+2) (one H L x) := by
  rw [one, Safe, Valid]
  have hcoef : 1*U ≤ 3*L*U := mul_le_mul_of_nonneg_right (by omega) hU
  rw [one_mul] at hcoef
  refine ⟨fun i => (hx i).trans hcoef, by omega, fun b => ?_⟩
  have hz : Bdd (if b then x else -x) U := by
    split
    · exact hx
    · exact neg_bound hx
  have h := digits_valid (L.natAbs.log2+1) hH (times_bound hz hL.le) hU
  have hsize : L*U + 2^(L.natAbs.log2+1)*U ≤ 3*L*U := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by have := digit_target hL; omega) hU
  exact Valid.bind (h.mono hsize le_rfl) (l := 0) (fun _ _ => True.intro)

theorem collect_safe {B : ℤ} {k : ℕ} {f : Fin m → SignPlan m ℤ}
    (h : ∀ i, Safe B k (f i)) (is : List (Fin m)) :
    Safe B (is.length*k) (collect f is) := by
  induction is with
  | nil => exact Safe.ret _ _ _
  | cons i is ih =>
    rw [collect, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Safe.bind (h i) fun _ => Safe.bind ih (l := 0) fun _ => Safe.ret _ _ _

end Observe

/-- Linear query coefficients grow by at most three times the price scale.
The bounds hold on every branch, including inconsistent answers. -/
theorem observe_safe_tight {C : Mat m} {L U : ℤ}
    (hC : ∀ i j, |C i j| ≤ U) (hL : 0 < L) (hU : 0 ≤ U) :
    SignPlan.Safe (3*L*U) (m * (L.natAbs.log2+4)+1) (observePlan C L) := by
  have hcoeff : 2*U ≤ 3*L*U := mul_le_mul_of_nonneg_right (by omega) hU
  have hmax := (largest_valid hC hU (List.ofFn id)).mono hcoeff le_rfl
  rw [List.length_ofFn] at hmax
  rw [observePlan, Safe,
    show m * (L.natAbs.log2+4)+1 = 2*m + (m * (L.natAbs.log2+2) + 1) by ring]
  refine Valid.bind hmax (fun H hH => ?_)
  rw [Valid]
  refine ⟨fun i => (neg_bound hH i).trans (by omega), by omega, fun b => ?_⟩
  split
  · exact True.intro
  · have hc := collect_safe (f := fun i => one H L (C i))
      (fun i => one_safe (hC i) hH hL hU) (List.ofFn id)
    rw [List.length_ofFn] at hc
    exact Safe.bind hc (l := 0) (fun _ => Safe.ret _ _ _)

theorem observe_safe {C : Mat m} {L U : ℤ}
    (hC : ∀ i j, |C i j| ≤ U) (hL : 0 < L) (hU : 0 ≤ U) :
    SignPlan.Safe (8*L*L*U) (m * (L.natAbs.log2+6)+1) (observePlan C L) := by
  apply (observe_safe_tight hC hL hU).mono
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by omega) hL.le) hU
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) 1

end StrongFace
