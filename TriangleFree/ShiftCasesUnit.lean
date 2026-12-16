-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReserveCases

@[expose] public section

/-! After paying for the required unit move, an integral residual of
one-norm at most one is either zero or a signed slot. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {u : Vec n}

theorem slot_sum (i : Fin n) : (∑ j, slot i j) = 1 := by simp [slot]

theorem signed_slot (hu : ∀ v, ∃ t : ℤ, u v = t) (b : (∑ v, |u v|) ≤ 1) :
    u = 0 ∨ (∃ j, u = -slot j) ∨ ∃ j, u = slot j := by
  by_cases zero : ∀ j, u j = 0
  · exact .inl (funext zero)
  push Not at zero
  obtain ⟨j,hj⟩ := zero
  have one : |u j| ≤ 1 := le_trans
    (single_le_sum (f := fun v => |u v|) (fun _ _ => abs_nonneg _) (mem_univ j)) b
  obtain ⟨t,ht⟩ := hu j
  have ne : t ≠ 0 := by
    intro eq
    simp [eq] at ht
    exact hj ht
  have val : t = -1 ∨ t = 1 := by
    rw [ht] at one
    have le : |t| ≤ 1 := by exact_mod_cast one
    obtain ⟨l,r⟩ := abs_le.mp le
    omega
  have eq : |u j| = 1 := by rcases val with e | e <;> norm_num [ht,e]
  have off (k : Fin n) (nk : k ≠ j) : u k = 0 := by
    rw [← add_sum_erase _ _ (mem_univ j),eq] at b
    have le := single_le_sum (f := fun v => |u v|) (fun _ _ => abs_nonneg _)
      (mem_erase.mpr ⟨nk,mem_univ k⟩)
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  right
  rcases val with e | e
  · refine .inl ⟨j,?_⟩
    funext k
    by_cases h : k = j
    · simp [slot,h,ht,e]
    · simp [slot,h,off k h]
  · refine .inr ⟨j,?_⟩
    funext k
    by_cases h : k = j
    · simp [slot,h,ht,e]
    · simp [slot,h,off k h]

end TriangleFree.Forest
