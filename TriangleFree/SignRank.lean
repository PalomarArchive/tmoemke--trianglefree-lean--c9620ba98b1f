-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignRoute

@[expose] public section

/-!
Use a separate ordering of the two old incidences for each group. List
the old incidences in the group first, then the others. Both lists use
the fixed edge order. This also specifies the slots of incoming turns.
-/
namespace TriangleFree.Signs
open Finset
variable {l : ℕ} (X g : Finset (Fin l))

def orderKey (i : Fin l) := if i ∈ g then i.val else i.val + l

theorem order_injective : Function.Injective (orderKey g) := by
  intro i j h
  apply Fin.ext
  unfold orderKey at h
  split at h <;> split at h <;> omega

def preceding (i : Fin l) := X.filter fun j => orderKey g j < orderKey g i

theorem earlier {i j : Fin l} (hi : i ∈ X) (lt : orderKey g i < orderKey g j) :
    (preceding X g i).card < (preceding X g j).card := by
  refine card_lt_card ⟨?_,fun h => ?_⟩
  · intro x hx
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,e.trans lt⟩
  · exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hi,lt⟩))).2

theorem first_iff {i : Fin l} (hi : i ∈ X) :
    (preceding X g i).card < (X ∩ g).card ↔ i ∈ g := by
  constructor
  · intro h
    by_contra hn
    have sub : X ∩ g ⊆ preceding X g i := by
      intro j hj
      obtain ⟨mj,gj⟩ := mem_inter.mp hj
      refine mem_filter.mpr ⟨mj,?_⟩
      simp only [orderKey,ite_eq_right hn,ite_eq_left gj]
      omega
    exact h.not_ge (card_le_card sub)
  · intro h
    refine card_lt_card ⟨?_,fun sub => ?_⟩
    · intro j hj
      obtain ⟨mj,lt⟩ := mem_filter.mp hj
      apply mem_inter.mpr
      refine ⟨mj,?_⟩
      by_contra hn
      simp only [orderKey,ite_eq_right hn,ite_eq_left h] at lt
      omega
    exact lt_irrefl _ (mem_filter.mp (sub (mem_inter.mpr ⟨hi,h⟩))).2

def numberSlot (i : Fin l) : Fin 2 :=
  if h : (preceding X g i).card < 2 then ⟨_,h⟩ else 0

theorem numberSlot_val (two : X.card = 2) {i : Fin l} (hi : i ∈ X) :
    (numberSlot X g i).val = (preceding X g i).card := by
  have h : (preceding X g i).card < X.card :=
    card_lt_card ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h hi)).2⟩
  rw [two] at h
  rw [numberSlot,dite_eq_left h]

theorem numberSlot_inj (two : X.card = 2) {i j : Fin l} (hi : i ∈ X) (hj : j ∈ X)
    (eq : numberSlot X g i = numberSlot X g j) : i = j := by
  have same := congrArg Fin.val eq
  rw [numberSlot_val X g two hi,numberSlot_val X g two hj] at same
  apply order_injective g
  exact le_antisymm (le_of_not_gt fun h => (earlier _ _ hj h).ne same.symm)
    (le_of_not_gt fun h => (earlier _ _ hi h).ne same)

def occupied (j : Fin 2) : Bool := decide (j.val < (X ∩ g).card)

theorem numberSlot_bit (two : X.card = 2) {i : Fin l} (hi : i ∈ X) :
    occupied X g (numberSlot X g i) = true ↔ i ∈ g := by
  rw [occupied,decide_eq_true_eq,numberSlot_val X g two hi,first_iff X g hi]

theorem occupied_count (two : X.card = 2) :
    ∑ j : Fin 2, (occupied X g j).toNat = (X ∩ g).card := by
  have le : (X ∩ g).card ≤ 2 := (card_le_card inter_subset_left).trans two.le
  have cases : (X ∩ g).card = 0 ∨ (X ∩ g).card = 1 ∨ (X ∩ g).card = 2 := by omega
  rw [Fin.sum_univ_two]
  unfold occupied
  rcases cases with h | h | h <;> rw [h] <;> decide

end TriangleFree.Signs
