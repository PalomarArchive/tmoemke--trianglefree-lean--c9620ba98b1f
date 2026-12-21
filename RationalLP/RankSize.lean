-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankMatrixData
public import RationalLP.RankRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Only the state matrix and the sum of rounded rows persist between
iterations. Independently of the oracle answer, each step multiplies
a common magnitude bound by at most a fixed polynomial in m and N.
The sign and the framing of both levels of lists are included below. -/
namespace RationalLP.Strict
open Turing.MultiTapeTM Matrix ComputableInPolyTime

def growth (m N : ℕ) : ℕ :=
  2 + m * (denom m N + (scale m N)^2) + scale m N

def limit (m N : ℕ) : ℕ :=
  let bits := growth m N * N^2 + 2
  let row := m * (2 * bits + 1)
  2 * (m * (2 * row + 1)) + 1 + row

theorem limit_time : ComputableInPolyTime (fun z : ℕ × ℕ => limit z.1 z.2)
    (encProd encUnary encUnary) encUnary := by
  have m := fst encUnary encUnary
  have N := snd encUnary encUnary
  have k := unary_mul' (unary_mul' (const 8) m) N
  have b := unary_mul' (unary_mul' (const 64) ((unary_pow 2).comp m)) N
  have d := unary_mul' b ((unary_pow 2).comp k)
  have g := unary_add' (unary_add' (const 2) (unary_mul' m
    (unary_add' d ((unary_pow 2).comp k)))) k
  have bits := unary_add' (unary_mul' g ((unary_pow 2).comp N)) (const 2)
  have row := unary_mul' m (unary_add' (unary_mul' (const 2) bits) (const 1))
  have table := unary_mul' m (unary_add' (unary_mul' (const 2) row) (const 1))
  exact unary_add' (unary_add' (unary_mul' (const 2) table) (const 1)) row

variable {m N t : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {y : Fin m → ℤ}

def Fits (N t : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (y : Fin m → ℤ) : Prop :=
  (∀ i j, |A i j| ≤ (growth m N : ℤ)^t) ∧ ∀ i, |y i| ≤ (growth m N : ℤ)^t

theorem fits_init (m N : ℕ) : Fits (m:=m) N 0 1 0 := by
  refine ⟨fun i j => ?_,fun _ => by simp⟩
  by_cases eq : i = j <;> simp [Matrix.one_apply,eq]

theorem fits_keep (h : Fits N t A y) : Fits N (t+1) A y := by
  have g : (1:ℤ) ≤ growth m N := by unfold growth; omega
  have step : (growth m N : ℤ)^t ≤ (growth m N : ℤ)^(t+1) :=
    pow_le_pow_right₀ g (by omega)
  exact ⟨fun i j => (h.1 i j).trans step,fun i => (h.2 i).trans step⟩

private theorem contract_entry (u : Fin m → ℤ) (N : ℕ) (i j : Fin m) :
    |contract N (roundRow N u) i j| ≤ (denom m N : ℤ) + (scale m N : ℤ)^2 := by
  rw [contract,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]
  apply (abs_sub _ _).trans
  apply add_le_add
  · by_cases eq : i = j <;> simp [Matrix.one_apply,eq]
  · rw [abs_mul,sq]
    exact mul_le_mul (roundRow_bound _ _ _) (roundRow_bound _ _ _) (abs_nonneg _) (by positivity)

theorem fits_step (h : Fits N t A y) (a : Fin m → ℤ) :
    let v := roundRow N (A *ᵥ a)
    Fits N (t+1) (contract N v * A) (y+v) := by
  let v := roundRow N (A *ᵥ a)
  have g : (1:ℤ) ≤ growth m N := by unfold growth; omega
  have hp := one_le_pow₀ (n:=t) g
  have hv (i) : |v i| ≤ (scale m N : ℤ) := roundRow_bound _ _ _
  refine ⟨fun i j => ?_,fun i => ?_⟩
  · rw [Matrix.mul_apply,pow_succ']
    calc
      _ ≤ ∑ k, |contract N v i k * A k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m, ((denom m N : ℤ) + (scale m N : ℤ)^2) * (growth m N : ℤ)^t := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (contract_entry _ _ _ _) (h.1 k j) (abs_nonneg _) (by positivity)
      _ = (m * ((denom m N : ℤ) + (scale m N : ℤ)^2)) * (growth m N : ℤ)^t := by
        simp [mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold growth
        push_cast
        omega
  · rw [Pi.add_apply,pow_succ']
    apply (abs_add_le _ _).trans
    calc
      _ ≤ (growth m N : ℤ)^t + scale m N := add_le_add (h.2 i) (hv i)
      _ ≤ (1 + (scale m N : ℤ)) * (growth m N : ℤ)^t := by
        rw [add_mul,one_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hp)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold growth
        omega

private theorem list_bound {α : Type} (enc : α ↪ List Bool) (x : Fin m → α)
    {k : ℕ} (h : ∀ i, (enc (x i)).length ≤ k) :
    (encList enc (List.ofFn x)).length ≤ m * (2*k+1) := by
  rw [length_encList,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin m, (2*k+1) := Finset.sum_le_sum fun i _ =>
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h i)) 1
    _ = _ := by simp

theorem fits_size (ht : t ≤ N^2) (h : Fits N t A y) :
    (encProd (encList (encList encIntBin)) (encList encIntBin) (pack A y)).length ≤
      limit m N := by
  have small (z : ℤ) (hz : |z| ≤ (growth m N : ℤ)^t) :
      (encIntBin z).length ≤ growth m N * N^2 + 2 := by
    have hz' : z.natAbs ≤ (growth m N)^t := by
      rw [← Int.natCast_natAbs] at hz
      exact_mod_cast hz
    rw [length_encIntBin]
    apply Nat.succ_le_succ
    apply Nat.size_le.mpr
    calc
      _ ≤ (2 ^ growth m N)^t := hz'.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(growth m N*t) := (pow_mul _ _ _).symm
      _ < 2^(growth m N * N^2 + 1) := by
        exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_iff.mpr (Nat.mul_le_mul_left _ ht))
  rw [length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (list_bound (encList encIntBin) (fun i => List.ofFn (A i))
      (fun i => list_bound encIntBin _ (fun j => small _ (h.1 i j))))) _)
    (list_bound encIntBin y fun i => small _ (h.2 i))

end RationalLP.Strict
