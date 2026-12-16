-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PagePath

@[expose] public section

/-! Reservation exchange in count form on even inputs. Labels are nested
at each vertex. The second label may be at the chosen vertex only if two
of its labels differ. These lemmas specialize exchange to a triangle. -/
namespace TriangleFree.Forest
variable {n m : ℕ} {G : Graph n m} {β : Type}
  {i j k : Fin n} {x y : Word m × β}

inductive Pairable : Vec n → Prop
  | empty : Pairable 0
  | more {r : Vec n} (hr : Pairable r) (u v : Fin n) : Pairable (r + (slot u + slot v))

theorem pairable_pair (i j : Fin n) : Pairable (slot i + slot j) := by
  simpa only [zero_add] using Pairable.empty.more i j

theorem pairable_del (s : Finset (Fin n)) : Pairable (del s) := by
  induction s using Finset.induction_on with
  | empty => rw [del_empty]; exact .empty
  | @insert a s ha ih => rw [del_insert_slot ha]; exact ih.more _ _

theorem del_two (h : i ≠ j) : del {i,j} = (slot i + slot i) + (slot j + slot j) := by
  rw [del_insert_slot (by simpa using h),del_single, add_comm]

theorem del_three (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
    del {i,j,k} = (slot i + slot i) + (slot j + slot j) + (slot k + slot k) := by
  rw [del_insert_slot (by simp [hi,hj]),del_two hk]
  ac_rfl

namespace Model
variable (P : Model G β)

def EvenExchange : Prop :=
  ∀ {i : Fin n} {r s : Vec n} {x y : Word m × β}, Pairable r → Pairable s →
    s i < r i → P.Valid r x → P.Valid s y →
      (s i + 2 ≤ r i ∧ P.Output x y r s (r - (slot i + slot i)) (s + (slot i + slot i))) ∨
      (∃ j, j ≠ i ∧ s j < r j ∧ P.Output x y r s (r - (slot i + slot j)) (s + (slot i + slot j))) ∨
       ∃ j, r j < s j ∧ P.Output x y r s (r - slot i + slot j) (s + slot i - slot j)

theorem exchange_single (ex : P.EvenExchange) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hx : P.Valid (slot i + slot k) x) (hy : P.Valid (del {j,k}) y) :
    P.Output x y (slot i + slot k) (del {j,k}) (slot j + slot k) (del {k} + slot i + slot j) ∨
    P.Output x y (slot i + slot k) (del {j,k}) (del {k}) (del {j} + slot i + slot k) := by
  rcases ex (i := i) (pairable_pair _ _) (pairable_del _) (by norm_num [del,slot,hi,hj]) hx hy
    with ⟨le,_⟩ | ⟨l,hl,h,_⟩ | ⟨l,h,o⟩
  · norm_num [del,slot,hi,hj] at le
  · by_cases eq : l = k
    · subst l
      norm_num [del,slot,hl] at h
    · simp [slot,hl,eq] at h
      linarith [del_nonneg {j,k} l]
  · have cases : l = j ∨ l = k := by
      by_contra! hne
      simp [del,hne.1,hne.2] at h
      exact (add_nonneg (slot_nonneg i l) (slot_nonneg k l)).not_gt h
    rcases cases with rfl | rfl
    · left
      rw [del_two hk] at o ⊢
      rw [del_single]
      convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
    · right
      rw [del_two hk] at o ⊢
      rw [del_single,del_single]
      convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)

theorem exchange_triple (ex : P.EvenExchange) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hx : P.Valid (del {i,j,k}) x) (hy : P.Valid (del {k}) y) :
    P.Output x y (del {i,j,k}) (del {k}) (del {j,k}) (del {i,k}) ∨
    P.Output x y (del {i,j,k}) (del {k}) (del {k} + slot i + slot j) (del {k} + slot i + slot j) := by
  rcases ex (i := i) (pairable_del _) (pairable_del _) (by norm_num [del,hj]) hx hy
    with ⟨_,o⟩ | ⟨l,hl,h,o⟩ | ⟨l,h,_⟩
  · left
    rw [del_three hi hj hk,del_single] at o ⊢
    rw [del_two hk,del_two hj]
    convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
  · have h' : l = j := by
      by_contra hn
      simp [del,hl,hn] at h
    subst l
    right
    rw [del_three hi hj hk,del_single] at o ⊢
    convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
  · by_cases eq : l = k
    · subst l
      simp [del] at h
    · simp [del,eq] at h
      split at h <;> norm_num at h

end Model
end TriangleFree.Forest
