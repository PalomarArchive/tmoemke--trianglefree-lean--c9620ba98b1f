-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.SearchWeights
meta import BitMatch.SearchWeights

@[expose] public section

/-!
Search the positive grid only. Zero denotes the absence of an improving direction,
including the case of an empty normalized section.
-/
namespace BitMatch
open Turing.MultiTapeTM ComputableInPolyTime

def gridRecover (ws : List ℚ) (test : ℚ → Bool) : ℚ :=
  (gridSearch (gridLimit ws) (fun k => test ((k : ℚ) / gridScale ws)) : ℚ) / gridScale ws

theorem gridRecover_time {α : Type} {src : α ↪ List Bool} {ws : α → List ℚ}
    {test : α → ℚ → Bool} (hws : ComputableInPolyTime ws src (encList encRat))
    (ht : ComputableInPolyTime (fun z : α × ℚ => test z.1 z.2)
      (encProd src encRat) encBool) :
    ComputableInPolyTime (fun x => gridRecover (ws x) (test x)) src encRat := by
  have d := rat_natCast.comp (gridScale_time.comp hws)
  have x := fst src encNat
  have hq := rat_div' (rat_natCast.comp (snd src encNat)) (d.comp x)
  have z := gridSearch_time
    (test := fun x k => test x ((k : ℚ) / gridScale (ws x)))
    (gridLimit_time.comp hws) (ht.comp (x.prod hq))
  exact rat_div' (rat_natCast.comp z) d

theorem gridRecover_spec (ws : List ℚ) (test : ℚ → Bool) (v : ℚ)
    (bound : ∃ z : ℕ, v * gridScale ws = (z : ℚ) ∧ z ≤ gridLimit ws)
    (ok : ∀ q > 0, test q = true ↔ q ≤ v) : gridRecover ws test = v := by
  obtain ⟨z,hz,hb⟩ := bound
  have hd := gridScale_pos ws
  have hit (k : ℕ) (hk : k > 0) : test ((k : ℚ) / gridScale ws) = true ↔ k ≤ z := by
    rw [ok _ (by positivity), div_le_iff₀ hd, hz]
    exact Nat.cast_le
  rw [gridRecover, gridSearch_spec _ hb hit, ← hz, mul_div_cancel_right₀ _ hd.ne']

#guard gridSearch 0 (fun _ => false) = 0
#guard gridSearch 20 (fun _ => false) = 0
#guard gridSearch 4096 (fun _ => true) = 4096
#guard gridRecover [] (fun q => decide (q ≤ 0)) = 0
#guard gridRecover [-1/3, 0] (fun _ => false) = 0
#guard gridRecover [-1/3, 0] (fun q => decide (q ≤ -1/6)) = 0
#guard gridRecover [1/2, -1/3, 0] (fun q => decide (q ≤ 5/18)) = 5/18
#guard bonusWeights [-1/3, 0, 1/2] = [10/3, 11/3, 25/6]

end BitMatch
