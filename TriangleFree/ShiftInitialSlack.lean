-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftCases
public import TriangleFree.ForestSlots

@[expose] public section

/-! Initial reservations leave a natural number of unoccupied incidence
slots. A pairable reservation leaves even total slack because each
ordinary edge consumes precisely two slots. -/
namespace TriangleFree.Forest
open Finset Graph
variable {n m : ℕ}

theorem Pairable.even_step {r : Vec n} (hr : Pairable r) : EvenStep r := by
  induction hr with
  | empty => exact ⟨0,by simp⟩
  | more _ i j ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+1,?_⟩
    simp only [Pi.add_apply, sum_add_distrib, ht, slot_sum, Int.cast_add, Int.cast_one]
    ring

variable (G : Graph n m)

def remainderSlots (X : Word m) (r : Vec n) : Vec n :=
  fun v => 2 - G.degree X v - r v

theorem degree_even_step (X : Word m) : EvenStep (G.degree X) := by
  have two (e : Fin m) : (∑ v, G.incidence v e) = 2 := by
    simp only [pair_slots (G.links_edge e),Pi.add_apply,sum_add_distrib,slot_sum]
    norm_num
  refine ⟨∑ e, if X e then 1 else 0,?_⟩
  unfold degree value
  rw [sum_comm]
  simp only [Int.cast_sum,mul_sum,← sum_mul,two]
  apply sum_congr rfl
  intro i _
  cases X i <;> simp [bit]

theorem remainder_natural {X : Word m} {r : Vec n} (hr : ∀ v, ∃ t : ℕ, r v = t)
    (hx : ∀ v, G.degree X v + r v ≤ 2) (v : Fin n) :
    ∃ t : ℕ, remainderSlots G X r v = t := by
  obtain ⟨d,hd⟩ := degree_nat G X v
  obtain ⟨t,ht⟩ := hr v
  have l := hx v
  rw [hd,ht] at l
  have h : d+t ≤ 2 := by exact_mod_cast l
  refine ⟨2 - (d+t),?_⟩
  rw [remainderSlots,hd,ht,Nat.cast_sub h,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem remainder_even_step (X : Word m) {r : Vec n} (hr : Pairable r) :
    EvenStep (remainderSlots G X r) := by
  obtain ⟨t,ht⟩ := hr.even_step
  obtain ⟨d,hd⟩ := degree_even_step G X
  refine ⟨(n : ℤ) - d - t,?_⟩
  simp only [remainderSlots, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, hd, ht, Int.cast_sub, Int.cast_natCast]
  ring

theorem initial_degree_le {X : Word m} {r : Vec n} (hr : ∀ v, ∃ t : ℕ, r v = t)
    (hx : ∀ v, G.degree X v + r v ≤ 2) (v : Fin n) : G.degree X v ≤ 2 := by
  have h := hx v
  obtain ⟨t,ht⟩ := hr v
  rw [ht] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h

end TriangleFree.Forest
