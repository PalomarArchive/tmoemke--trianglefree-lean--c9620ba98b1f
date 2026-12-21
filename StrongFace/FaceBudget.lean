-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBase
import Mathlib.Tactic.GCongr

/-!
# Uniform integer bounds for exposed-face reduction

All scales are powers of the same integer. The number of bits for a query
is bounded by a fixed polynomial even after all the objectives are packed.
-/
@[expose] public section
namespace StrongFace

def base (m : ℕ) : ℤ := 2 ^ ((m+2)^2)
def tol (m i : ℕ) := base m ^ (6*i+1)
def probe (m i : ℕ) := base m ^ 4 * tol m i
def scale (m : ℕ) := base m ^ 3 * tol m m
def budget (m : ℕ) := base m ^ 6 * tol m m
def reserve (m i : ℕ) := (base m ^ 2 * budget m)^i

variable {m i : ℕ}

theorem size_le_base (m : ℕ) : (m:ℤ) + 2 ≤ base m := by
  unfold base
  have he : m+2 ≤ (m+2)^2 := by nlinarith
  exact_mod_cast (Nat.lt_two_pow_self (n := m+2)).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) he)

theorem factorial_le_base (m : ℕ) : (m.factorial:ℤ) ≤ base m := by
  unfold base
  have h : m.factorial ≤ (2:ℕ)^((m+2)^2) := by
    calc
      _ ≤ m^m := Nat.factorial_le_pow _
      _ ≤ (2^m)^m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(m*m) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact_mod_cast h

theorem base_gt_one (m : ℕ) : 1 < base m := by
  have := size_le_base m
  omega

theorem base_pos (m : ℕ) : 0 < base m := zero_lt_one.trans (base_gt_one m)

theorem tol_pos (m i : ℕ) : 0 < tol m i := pow_pos (base_pos _) _

theorem scale_pos (m : ℕ) : 0 < scale m :=
  mul_pos (pow_pos (base_pos _) _) (tol_pos _ _)

theorem budget_pos (m : ℕ) : 0 < budget m :=
  mul_pos (pow_pos (base_pos _) _) (tol_pos _ _)

theorem reserve_pos (m i : ℕ) : 0 < reserve m i :=
  pow_pos (mul_pos (pow_pos (base_pos _) _) (budget_pos _)) _

theorem mfact_le (m : ℕ) : (m:ℤ) * m.factorial ≤ base m ^ 2 := by
  rw [sq]
  have h : (m:ℤ) ≤ base m := by have := size_le_base m; omega
  exact mul_le_mul h (factorial_le_base m) (by positivity) (base_pos _).le

theorem probe_gt (m i : ℕ) :
    (m:ℤ)*((m:ℤ)*m.factorial*tol m i) < probe m i := by
  have hm : (m:ℤ) ≤ base m := by have := size_le_base m; omega
  have ht := tol_pos m i
  have hb := base_pos m
  calc
    _ ≤ base m * (base m ^ 2 * tol m i) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_right (mfact_le m) ht.le) (by positivity) hb.le
    _ = base m ^ 3 * tol m i := by ring
    _ < probe m i := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (base_gt_one m) (by decide)) ht

theorem probe_large (m i : ℕ) : (m:ℤ) < probe m i := by
  have hm : (m:ℤ) < base m := by have := size_le_base m; omega
  have hb := base_pos m
  have ht : 1 ≤ tol m i := tol_pos m i
  calc
    _ < base m := hm
    _ = base m ^ 1 * 1 := by ring
    _ ≤ probe m i := mul_le_mul (pow_le_pow_right₀ (base_gt_one m).le (by decide)) ht
      zero_le_one (by positivity)

theorem tol_mono {j : ℕ} (h : i ≤ j) : tol m i ≤ tol m j :=
  pow_le_pow_right₀ (base_gt_one _).le (by omega : 6*i+1 ≤ 6*j+1)

theorem tol_grow (m i : ℕ) : tol m i ≤ tol m (i+1) := tol_mono (Nat.le_succ _)

theorem tol_succ (m i : ℕ) : tol m (i+1) = base m ^ 6 * tol m i := by
  unfold tol
  rw [← pow_add, show 6*(i+1)+1 = 6+(6*i+1) by omega]

theorem probe_next (m i : ℕ) : probe m i * ((m:ℤ)*m.factorial) ≤ tol m (i+1) := by
  have hp := (show 0 ≤ (m:ℤ) by positivity).trans (probe_large m i).le
  calc
    _ ≤ probe m i * base m ^ 2 := mul_le_mul_of_nonneg_left (mfact_le m) hp
    _ = tol m (i+1) := by rw [tol_succ, probe]; ring

theorem scale_large (hi : i ≤ m) : (m:ℤ)*m.factorial*tol m i < scale m := by
  have hb := base_pos m
  calc
    _ ≤ base m ^ 2 * tol m m :=
      mul_le_mul (mfact_le m) (tol_mono hi) (tol_pos _ _).le (by positivity)
    _ < scale m :=
      mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (base_gt_one m) (by decide)) (tol_pos _ _)

private theorem add_budget {x y : ℤ}
    (hx : x ≤ base m ^ 5 * tol m m) (hy : y ≤ base m ^ 5 * tol m m) :
    x + y ≤ budget m := by
  have hb := base_pos m
  have ht := tol_pos m m
  calc
    _ ≤ base m ^ 5 * tol m m + base m ^ 5 * tol m m := add_le_add hx hy
    _ = 2 * (base m ^ 5 * tol m m) := (two_mul _).symm
    _ ≤ base m * (base m ^ 5 * tol m m) :=
      mul_le_mul_of_nonneg_right (by have := size_le_base m; omega) (by positivity)
    _ = budget m := by rw [budget]; ring

private theorem scale_le_half (m : ℕ) : scale m ≤ base m ^ 5 * tol m m :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_gt_one m).le (by decide)) (tol_pos _ _).le

theorem probe_budget (hi : i ≤ m) :
    scale m + probe m i * (m.factorial:ℤ) ≤ budget m := by
  apply add_budget (scale_le_half m)
  have ht := tol_pos m m
  have hb := base_pos m
  calc
    _ ≤ (base m ^ 4 * tol m m) * base m :=
      mul_le_mul (mul_le_mul_of_nonneg_left (tol_mono hi) (by positivity))
        (factorial_le_base _) (by positivity) (by positivity)
    _ = _ := by ring

theorem cut_budget (hi : i ≤ m) :
    (m.factorial:ℤ)*scale m + (m:ℤ)*m.factorial*tol m i ≤ budget m := by
  apply add_budget _ ((scale_large hi).le.trans (scale_le_half m))
  calc
    _ ≤ base m * scale m := mul_le_mul_of_nonneg_right (factorial_le_base m) (scale_pos _).le
    _ = base m ^ 4 * tol m m := by rw [scale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_gt_one m).le (by decide))
      (tol_pos _ _).le

theorem reserve_next (m i : ℕ) :
    ((m:ℤ)*budget m + 1)*reserve m i + budget m ≤ reserve m (i+1) := by
  have hb : 1 ≤ budget m := budget_pos m
  have hr : 1 ≤ reserve m i := reserve_pos m i
  have ht := budget_pos m
  have hs := reserve_pos m i
  have hm : (m:ℤ)+2 ≤ base m ^ 2 :=
    (size_le_base m).trans (by simpa using
      (pow_le_pow_right₀ (base_gt_one m).le (by decide : 1 ≤ (2:ℕ))))
  calc
    _ ≤ ((m:ℤ)*budget m + budget m)*reserve m i + budget m*reserve m i :=
      add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hb _) hs.le)
        (le_mul_of_one_le_right ht.le hr)
    _ = ((m:ℤ)+2) * budget m * reserve m i := by ring
    _ ≤ base m ^ 2 * budget m * reserve m i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm ht.le) hs.le
    _ = reserve m (i+1) := (pow_succ' _ _).symm

theorem reserve_pow (m i : ℕ) :
    reserve m i = (2:ℤ)^(((m+2)^2 * (6*m+9))*i) := by
  unfold reserve budget tol base
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
  congr 1
  ring

theorem reserve_mono {j : ℕ} (h : i ≤ j) : reserve m i ≤ reserve m j := by
  rw [reserve_pow, reserve_pow]
  exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ h)

theorem scale_pow (m : ℕ) : scale m = (2:ℤ)^((m+2)^2 * (6*m+4)) := by
  unfold scale tol base
  rw [← pow_add, ← pow_mul]
  congr 1
  ring

theorem scale_log (m : ℕ) : (scale m).natAbs.log2 = (m+2)^2 * (6*m+4) := by
  rw [scale_pow, Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide, Nat.log2_two_pow]

theorem scale_budget (m : ℕ) : scale m ≤ budget m :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_gt_one m).le (by decide)) (tol_pos _ _).le

theorem reserve_transform :
    (m:ℤ)*m.factorial*((m:ℤ)*reserve m i) ≤ reserve m (i+1) := by
  have hm : (m:ℤ) ≤ budget m := by
    have h := size_le_base m
    have ht : 1 ≤ tol m m := tol_pos m m
    calc
      _ ≤ base m := by omega
      _ = base m ^ 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (base_gt_one m).le (by decide)) ht
        zero_le_one (pow_pos (base_pos _) _).le
  calc
    _ ≤ base m ^ 2 * (budget m * reserve m i) :=
      mul_le_mul (mfact_le m) (mul_le_mul_of_nonneg_right hm (reserve_pos m i).le)
        (mul_nonneg (by positivity) (reserve_pos m i).le) (by positivity)
    _ = reserve m (i+1) := by rw [← mul_assoc]; exact (pow_succ' _ _).symm

theorem reserve_sign (m : ℕ) :
    8 * scale m * scale m * reserve m m ≤ reserve m (m+2) := by
  rw [scale_pow, reserve_pow, reserve_pow, show (8:ℤ) = 2^3 by decide,
    ← pow_add, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by decide)
  nlinarith

end StrongFace
