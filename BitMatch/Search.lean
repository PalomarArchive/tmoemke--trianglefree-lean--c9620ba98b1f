-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

@[expose] public section

/-!
The lower endpoint zero always succeeds. The time bound requires no
monotonicity. Only the correctness theorem uses the threshold contract.
-/
namespace BitMatch
open Turing.MultiTapeTM ComputableInPolyTime

def halfStep (test : ℕ → Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  let m := (p.1+p.2)/2
  if decide (m = 0) || test m then (m,p.2) else (p.1,m)

private theorem halfStep_find (test : ℕ → Bool) (v : ℕ)
    (ht : ∀ i, i = 0 ∨ test i = true ↔ i ≤ v) (f l h : ℕ)
    (hl : l ≤ v) (hh : v < h) (hd : h ≤ l + 2^f) :
    ((halfStep test)^[f] (l,h)).1 = v := by
  induction f generalizing l h with
  | zero =>
    simp only [pow_zero] at hd
    exact show l = v by omega
  | succ f ih =>
    rw [Function.iterate_succ_apply, pow_succ] at *
    simp only [halfStep, Bool.or_eq_true, decide_eq_true_eq, ht]
    split <;> apply ih <;> omega

private abbrev intervalEnc := encProd encNat encNat

private theorem interval_length (test : ℕ → Bool) (f h : ℕ) :
    (intervalEnc ((halfStep test)^[f] (0,h))).length ≤ 3 * h.size + 1 := by
  have inv : ((halfStep test)^[f] (0,h)).1 ≤ h ∧ ((halfStep test)^[f] (0,h)).2 ≤ h := by
    induction f with
    | zero => exact ⟨Nat.zero_le _,le_rfl⟩
    | succ f ih =>
      rw [Function.iterate_succ_apply']
      generalize (halfStep test)^[f] (0,h) = p at *
      simp only [halfStep]
      split <;> simp only <;> omega
  have h₁ := Nat.size_le_size inv.1
  have h₂ := Nat.size_le_size inv.2
  simp only [intervalEnc,length_encProd,encNat_apply,Nat.size_eq_bits_len] at h₁ h₂ ⊢
  omega

variable {α : Type} {src : α ↪ List Bool}

private theorem half_time {test : α → ℕ → Bool} {h f : α → ℕ}
    (ht : ComputableInPolyTime (fun z : α × ℕ => test z.1 z.2)
      (encProd src encNat) encBool)
    (hf : ComputableInPolyTime f src encUnary) (hh : ComputableInPolyTime h src encNat) :
    ComputableInPolyTime (fun x => ((halfStep (test x))^[f x] (0,h x)).1) src encNat := by
  have p := snd src intervalEnc
  have m := binary_div' (binary_add' p.fst' p.snd') (const 2)
  have st : ComputableInPolyTime (fun z : α × (ℕ × ℕ) => halfStep (test z.1) z.2)
      (encProd src intervalEnc) intervalEnc :=
    (bool_or.comp ((m.decide_eq' (const 0)).prod (ht.comp ((fst _ _).prod m)))).ite
      (m.prod p.snd') (p.fst'.prod m)
  have hb := unary_add' (unary_mul' (const 3) (binary_size.comp hh)) (const 1)
  exact (iterateWith (step := fun z => halfStep (test z)) id' hf
    ((const 0).prod hh) st hb.polyBounded (fun z i _ => interval_length (test z) i (h z))).fst'

/-- Search [0,h] with zero accepted by convention. -/
def gridSearch (h : ℕ) (test : ℕ → Bool) : ℕ :=
  ((halfStep test)^[h.size] (0,h+1)).1

theorem gridSearch_spec {h v : ℕ} (test : ℕ → Bool) (bound : v ≤ h)
    (ok : ∀ k > 0, test k = true ↔ k ≤ v) : gridSearch h test = v := by
  refine halfStep_find test v ?_ _ _ _ (Nat.zero_le _) (Nat.lt_succ_of_le bound) ?_
  · rintro (_|k)
    · simp
    · simp [ok _ (Nat.succ_pos k)]
  · simpa only [zero_add] using Nat.succ_le_of_lt (Nat.size_le.mp (le_refl h.size))

theorem gridSearch_time {h : α → ℕ} {test : α → ℕ → Bool}
    (hh : ComputableInPolyTime h src encNat)
    (ht : ComputableInPolyTime (fun z : α × ℕ => test z.1 z.2) (encProd src encNat) encBool) :
    ComputableInPolyTime (fun x => gridSearch (h x) (test x)) src encNat :=
  half_time ht (binary_size.comp hh) (binary_add' hh (const 1))

end BitMatch
