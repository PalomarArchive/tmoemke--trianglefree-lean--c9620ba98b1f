-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Search
public import Mathlib.Data.Rat.Floor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial

@[expose] public section

/-!
A grid for signed rational objectives. Multiplication by the product of
denominators makes every integral change of the objective integral.
The factorial also clears the Hamming distance in a normalized direction.
No integer of the size of the scale is used as a loop count.
-/
namespace BitMatch
open Turing.MultiTapeTM ComputableInPolyTime

def gridScale (ws : List ℚ) : ℕ :=
  ws.length.factorial * (ws.map Rat.den).prod

def gridLimit (ws : List ℚ) : ℕ :=
  ⌊(ws.map abs).sum * (gridScale ws : ℚ)⌋.toNat

def bonusWeights (ws : List ℚ) : List ℚ :=
  ws.map fun q => q + (1 + (ws.map abs).sum) * 2

theorem gridScale_time :
    ComputableInPolyTime gridScale (encList encRat) encNat :=
  binary_mul' (binary_factorial.comp (length_list encRat)) (binary_prod.comp (.map rat_den))

private theorem abs_time : ComputableInPolyTime (abs : ℚ → ℚ) encRat encRat := by
  apply ((rat_lt' id' (const 0)).ite rat_neg id').of_enc_eq
  intro q
  by_cases h : q < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

theorem gridLimit_time :
    ComputableInPolyTime gridLimit (encList encRat) encNat :=
  intBin_toNat.comp (rat_floor' (rat_mul' (rat_sum.comp (.map abs_time))
    (rat_natCast.comp gridScale_time)))

theorem bonusWeights_time :
    ComputableInPolyTime bonusWeights (encList encRat) (encList encRat) := by
  have b := rat_mul' (rat_add' (const 1) (rat_sum.comp (.map abs_time))) (const 2)
  exact mapWithInput (f := fun ws q => q + (1 + (ws.map abs).sum) * 2)
    id' (rat_add' (snd _ _) (b.comp (fst _ _)))

private theorem prod_den_pos (ws : List ℚ) : 0 < (ws.map Rat.den).prod := by
  induction ws with
  | nil => exact Nat.zero_lt_one
  | cons q qs ih => exact Nat.mul_pos q.den_pos ih

theorem gridScale_pos (ws : List ℚ) : 0 < (gridScale ws : ℚ) :=
  Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (prod_den_pos ws))

end BitMatch
