-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceSchedule
public import TriangleFree.DigitsFactor
public import TriangleFree.SeparateRows

/-!
# Rational input and intermediate register sizes

Both registers always admit the same denominator, the product of the
input denominators. The scaled sum of absolute weights fits in the total
input weight length, so the numerator bound needs no additional factor
for the number of terms. The reduced rational encodings are bounded too.
-/

@[expose] public section
namespace StrongFace

open TriangleFree (Vec weightBits commonDen ratBits)
open TriangleFree.Strong (scaled scaled_spec)
variable {n m d : ℕ}

/-- The integer numerator before canceling common factors. -/
def registerNum (w : Vec m) (z : Z m) : ℤ := scaled w ⬝ᵥ z

private theorem scaled_abs_bound (w : Vec m) : (∑ i, |scaled w i|) < (2 : ℤ) ^ weightBits w := by
  have hc : ((∑ i, |scaled w i| : ℤ) : ℚ) = (∑ i, |w i|) * commonDen w := by
    rw [Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_abs, (scaled_spec w i).1, abs_mul,
      abs_of_pos (TriangleFree.commonDen_pos w)]
  have hb := hc.trans_lt ((le_abs_self _).trans_lt (TriangleFree.sum_abs_scaled w).2)
  exact_mod_cast hb

set_option maxHeartbeats 600000 in
theorem registerNum_bound (w : Vec m) {z : Z m} (hz : Bdd z (2^d)) :
    |registerNum w z| < 2 ^ (d + weightBits w) := by
  have hsum := scaled_abs_bound w
  calc
    |registerNum w z| ≤ ∑ i, |scaled w i * z i| :=
      Finset.abs_sum_le_sum_abs (fun i => scaled w i * z i) Finset.univ
    _ ≤ ∑ i, |scaled w i| * 2^d := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
    _ = (∑ i, |scaled w i|) * 2^d := (Finset.sum_mul ..).symm
    _ < 2 ^ weightBits w * 2^d := mul_lt_mul_of_pos_right hsum (by positivity)
    _ = 2 ^ (d + weightBits w) := by rw [pow_add, mul_comm]

theorem val_rational_eq (w : Vec m) (z : Z m) :
    val (fun i => (w i : ℝ)) z = (registerNum w z : ℝ) / commonDen w := by
  have hD : 0 < (commonDen w : ℝ) := by exact_mod_cast TriangleFree.commonDen_pos w
  apply (eq_div_iff hD.ne').mpr
  rw [val, Finset.sum_mul, registerNum, dotProduct, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (scaled w i : ℝ) = (w i : ℝ) * (commonDen w : ℝ) := by
    exact_mod_cast (scaled_spec w i).1
  rw [Int.cast_mul, hs]
  ring

theorem register_bits {a : ℤ} {D b : ℕ}
    (hD : 0 < D) (hD' : D ≤ 2^b) (ha : |a| < 2^b) :
    ratBits ((a : ℚ) / D) ≤ 1 + 2 * (b + 1) := by
  have hsmall : D < 2^(b+1) :=
    hD'.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have he : (a : ℚ) / D * D = (a : ℚ) :=
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hD).ne'
  apply TriangleFree.FitsBits.bound
  refine TriangleFree.fitsBits_of_scaled hD hsmall ⟨a,he⟩ ?_
  rw [he]
  have h' : |a| < 2^(b+1) := ha.trans (pow_lt_pow_right₀ (by decide) (by omega))
  exact_mod_cast h'

/-- The unreduced integer representation and a bit bound on the reduced value. -/
theorem val_rational (w : Vec m) {z : Z m} (hz : Bdd z (2^d)) :
    0 < commonDen w ∧ commonDen w ≤ 2 ^ weightBits w ∧
    |registerNum w z| < 2 ^ (d + weightBits w) ∧
    val (fun i => (w i : ℝ)) z = (registerNum w z : ℝ) / commonDen w ∧
    ratBits ((registerNum w z : ℚ) / commonDen w) ≤ 1 + 2 * (d + weightBits w + 1) := by
  have hD : 0 < commonDen w := Nat.cast_pos.mp (TriangleFree.commonDen_pos w)
  have hlo := TriangleFree.commonDen_le w
  have hhi := registerNum_bound w hz
  exact ⟨hD,hlo,hhi,val_rational_eq w z,
    register_bits hD (hlo.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))) hhi⟩


namespace AddMachine

/-- Rational arithmetic follows the very same addition and subtraction
program as the real instructions. -/
noncomputable def castPair (s : ℚ × ℚ) : ℝ × ℝ := ((s.1 : ℝ), (s.2 : ℝ))

theorem exec_cast (w : Vec m) (s : ℚ × ℚ) (p : List (Op m)) :
    castPair (exec w s p) = exec (fun i => (w i : ℝ)) (castPair s) p := by
  induction p generalizing s with
  | nil => rfl
  | cons op p ih =>
    change castPair (exec w (step w s op) p) =
      exec _ (step _ (castPair s) op) p
    rw [ih]
    congr 1
    cases op <;> simp [castPair,step]

theorem exec_cast_zero (w : Vec m) (p : List (Op m)) :
    castPair (exec w (0,0) p) = exec (fun i => (w i : ℝ)) (0,0) p := by
  rw [exec_cast]
  simp [castPair]

end AddMachine

/-- Executable rational realization of one comparison. -/
def rationalSign (w : Vec m) (z : Z m) : Bool :=
  decide (0 ≤ (AddMachine.exec w (0,0) (AddMachine.program z)).1)

theorem rationalSign_eq (w : Vec m) :
    rationalSign w = signOracle (fun i => (w i : ℝ)) := by
  funext z
  rw [← evalSign_spec, rationalSign, evalSign]
  simp only [← AddMachine.exec_cast_zero, AddMachine.castPair, Rat.cast_nonneg]

theorem optimize_rational (e : Fin m → Fin n × Fin n) (mode : Bool) (w : Vec m) :
    optimizeWith e mode (rationalSign w) = optimize e mode (fun i => (w i : ℝ)) := by
  rw [rationalSign_eq]
  rfl


/-- Simultaneous bounds on both working registers after every prefix
of every sign query in either graph task. Both values use the same
positive denominator. The reduced encodings include their sign bits. -/
theorem graph_registers_rational (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : Vec m) {z : Z m}
    (hz : Event.form z ∈ schedule e mode (fun i => (w i : ℝ)))
    {p q : List (AddMachine.Op m)} (hp : AddMachine.program z = p ++ q) :
    let D := commonDen w
    let L := exponent m + weightBits w
    0 < D ∧ D ≤ 2 ^ weightBits w ∧
    ∃ a b : ℤ, |a| < 2 ^ L ∧ |b| < 2 ^ L ∧
      ratBits ((a : ℚ) / D) ≤ 1 + 2 * (L+1) ∧
      ratBits ((b : ℚ) / D) ≤ 1 + 2 * (L+1) ∧
      AddMachine.exec (fun i => (w i : ℝ)) (0,0) p =
        ((a : ℝ) / D, (b : ℝ) / D) ∧
      AddMachine.exec w (0,0) p = ((a : ℚ) / D, (b : ℚ) / D) := by
  obtain ⟨x,y,hx,hy,hr⟩ :=
    graph_registers e ho hs mode (fun i => (w i : ℝ)) hz hp
  obtain ⟨hD,hbound,hxnum,hxeq,hxbits⟩ := val_rational w hx
  obtain ⟨_,_,hynum,hyeq,hybits⟩ := val_rational w hy
  rw [hxeq,hyeq] at hr
  refine ⟨hD,hbound,registerNum w x,registerNum w y,hxnum,hynum,hxbits,hybits,hr,?_⟩
  have he := (AddMachine.exec_cast_zero w p).trans hr
  apply Prod.ext
  · have h := congrArg Prod.fst he
    simp only [AddMachine.castPair] at h
    exact_mod_cast h
  · have h := congrArg Prod.snd he
    simp only [AddMachine.castPair] at h
    exact_mod_cast h

end StrongFace
