-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftBase
public import TriangleFree.ShiftSlackBase

@[expose] public section

/-! Pair the unoccupied units. Two units at the same vertex are permitted.
Only the final block can have odd size, and then the original total is odd. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ}

theorem slack_piece {a : Vec n} (ha : ∀ v, ∃ t : ℕ, a v = t)
    (bound : (∑ v, a v) ≤ 2) : (∀ v, 0 ≤ a v) ∧ Step a := by
  have nn (v : Fin n) : 0 ≤ a v := by
    obtain ⟨t,ht⟩ := ha v
    rw [ht]
    positivity
  refine ⟨nn, fun v => ?_, ?_⟩
  · obtain ⟨t,ht⟩ := ha v
    exact ⟨t, by simpa using ht⟩
  · simpa only [abs_of_nonneg (nn _)] using bound

theorem slack_partition (a : Vec n) (ha : ∀ v, ∃ t : ℕ, a v = t) :
    ∃ (l : ℕ) (d : Fin l → Vec n), (∑ i, d i) = a ∧ (∀ i v, 0 ≤ d i v) ∧
      (∀ i, Step (d i)) ∧ (EvenStep a → ∀ i, EvenStep (d i)) := by
  obtain ⟨k,hk⟩ := slack_total ha
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases small : k ≤ 2
    · have h := slack_piece ha (hk.trans_le (by exact_mod_cast small))
      exact ⟨1,fun _ => a,by rw [Fin.sum_univ_one],fun _ => h.1,fun _ => h.2,fun e _ => e⟩
    have large : (2 : ℚ) < k := by exact_mod_cast (lt_of_not_ge small)
    obtain ⟨i,hi,si⟩ := slack_remove ha (by linarith)
    obtain ⟨j,hj,sj⟩ := slack_remove hi (by linarith)
    have sub : (∑ v, (a - slot i - slot j) v) = ((k-2 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_ofNat]
      linarith
    obtain ⟨l,d,total,nn,steps,even⟩ := ih (k-2) (by omega) _ hj sub
    have sum : (∑ v, (slot i + slot j) v) = 2 := by norm_num [slot,sum_add_distrib]
    have pair := slack_piece (pairable_pair i j).natural sum.le
    let d' : Fin (l+1) → Vec n := Fin.cons (slot i + slot j) d
    refine ⟨l+1,d',?_,?_,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [d',Fin.cons_zero,Fin.cons_succ,total]
      funext v
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    · intro p
      refine Fin.cases ?_ (fun u => ?_) p
      · exact pair.1
      · simpa only [d',Fin.cons_succ] using nn u
    · intro p
      refine Fin.cases ?_ (fun u => ?_) p
      · exact pair.2
      · simpa only [d',Fin.cons_succ] using steps u
    · rintro ⟨t,ht⟩ p
      have remain : EvenStep (a - slot i - slot j) := by
        refine ⟨t-1,?_⟩
        rw [Int.cast_sub,Int.cast_one]
        linarith
      refine Fin.cases ?_ (fun u => ?_) p
      · exact ⟨1,by simpa only [d',Fin.cons_zero,Int.cast_one,mul_one] using sum⟩
      · simpa only [d',Fin.cons_succ] using even remain u

end TriangleFree.Forest
