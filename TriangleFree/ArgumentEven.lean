-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ArgumentBase

@[expose] public section

/-! Any nonnegative integral reservation of even total is a sum of
pairs of slots. An argument contributes one unit to parity, regardless
of whether it frees or consumes capacity. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {ι : Type} {T : Finset (Fin n)} {f : ι → Fin n} {A : Finset ι}
    {r : Vec n}

theorem take_slot (h : ∀ i, ∃ t : ℕ, r i = t) (pos : 0 < ∑ i, r i) :
    ∃ i : Fin n, ∀ j : Fin n, ∃ t : ℕ, (r - slot i) j = t := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < r i := by
    by_contra! no
    exact pos.not_ge (sum_nonpos fun i _ => no i)
  refine ⟨i,fun j => ?_⟩
  obtain ⟨t,eq⟩ := h j
  by_cases ji : j = i
  · subst j
    cases t with
    | zero => simp [eq] at hi
    | succ t => exact ⟨t,by simp [slot,eq]⟩
  · exact ⟨t,by simp [slot,eq,ji]⟩

theorem pairable_of_sum (h : ∀ i, ∃ t : ℕ, r i = t) (even : EvenStep r) :
    Pairable r := by
  obtain ⟨q,hq⟩ := even
  have pos : 0 ≤ q := by
    have nonneg : 0 ≤ ∑ i, r i := by
      apply sum_nonneg
      intro i _
      obtain ⟨t,eq⟩ := h i
      exact eq.ge.trans' (Nat.cast_nonneg t)
    exact_mod_cast (show (0 : ℚ) ≤ q by linarith)
  lift q to ℕ using pos
  rw [Int.cast_natCast] at hq
  induction q generalizing r with
  | zero =>
    have nn (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : 0 ≤ r i := by
      obtain ⟨t,eq⟩ := h i
      rw [eq]
      exact Nat.cast_nonneg _
    have zero : r = 0 := by
      funext i
      apply le_antisymm _ (nn i (mem_univ i))
      exact (single_le_sum nn (mem_univ i)).trans (by simp [hq])
    rw [zero]
    exact .empty
  | succ q ih =>
    rw [Nat.cast_succ] at hq
    have nn : (0 : ℚ) ≤ q := Nat.cast_nonneg _
    obtain ⟨i,hi⟩ := take_slot h (by linarith)
    obtain ⟨j,hj⟩ := take_slot hi (by
      simp only [Pi.sub_apply,sum_sub_distrib,slot_sum]
      linarith)
    have small : Pairable (r - slot i - slot j) := ih hj (by
      simp only [Pi.sub_apply,sum_sub_distrib,slot_sum]
      linarith)
    simpa only [sub_sub,sub_add_cancel] using small.more i j

theorem FitsTree.natural (h : FitsTree T f A) (i : Fin n) :
    ∃ t : ℕ, demand T f A i = t := by
  rw [demand_apply]
  by_cases hi : i ∈ T
  · exact ⟨2 - (A.filter fun t => f t = i).card, by simp [hi,Nat.cast_sub (h i hi)]⟩
  · exact ⟨_,ite_eq_right hi⟩

theorem demand_even (T : Finset (Fin n)) (f : ι → Fin n) (even : Even A.card) :
    EvenStep (demand T f A) := by
  obtain ⟨p,hp⟩ := even
  have base : ∑ i, del T i = 2 * (T.card : ℚ) := by
    simp [del,mul_comm]
  have term (t : ι) : (∑ i, changeSlot T (f t) i) =
      1 - (if f t ∈ T then (2 : ℚ) else 0) := by
    by_cases h : f t ∈ T <;> norm_num [changeSlot,h,slot_sum,sum_neg_distrib]
  refine ⟨(T.card : ℤ) + p - (A.filter fun t => f t ∈ T).card,?_⟩
  simp only [demand,Pi.add_apply,Finset.sum_apply,sum_add_distrib,base]
  rw [sum_comm]
  simp only [term,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,hp,
    Nat.cast_add,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  ring

theorem FitsTree.pairable (h : FitsTree T f A) (even : Even A.card) :
    Pairable (demand T f A) :=
  pairable_of_sum h.natural (demand_even T f even)

end TriangleFree.Forest
