-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReserveCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Peel one unit from a nonempty natural-valued slack profile. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ}

theorem slack_total {a : Vec n} (ha : ∀ v, ∃ t : ℕ, a v = t) :
    ∃ k : ℕ, (∑ v, a v) = k := by
  let t (v : Fin n) := (ha v).choose
  refine ⟨∑ v, t v,?_⟩
  rw [Nat.cast_sum]
  exact sum_congr rfl fun v _ => (ha v).choose_spec

theorem slack_remove {a : Vec n} (ha : ∀ v, ∃ t : ℕ, a v = t)
    (pos : 0 < ∑ v, a v) :
    ∃ i : Fin n, (∀ v, ∃ t : ℕ, (a - slot i) v = t) ∧
      (∑ v, (a - slot i) v) = (∑ v, a v) - 1 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp [h] at pos
  refine ⟨i,?_,?_⟩
  · intro v
    obtain ⟨t,ht⟩ := ha v
    by_cases h : v = i
    · subst v
      have nz : t ≠ 0 := by rintro rfl; simp [ht] at hi
      refine ⟨t-1,?_⟩
      rw [Pi.sub_apply,ht,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr nz)]
      simp [slot]
    · exact ⟨t,by simp [slot,h,ht]⟩
  · simp [sum_sub_distrib,slot]

end TriangleFree.Forest
