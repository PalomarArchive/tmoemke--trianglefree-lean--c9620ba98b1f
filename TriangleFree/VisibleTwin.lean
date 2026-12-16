-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleSat
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-! A pair of adjacent vertices sharing three neighbors is saturated.
Their transposition preserves every multiplicity but changes the coloring. -/
namespace TriangleFree.Graph.Visible

variable {α : Type*} [Fintype α] [DecidableEq α] {P Q : α → α → Bool}

def load (P Q : α → α → Bool) (x y : α) := bit (P x y) + bit (Q x y)

omit [Fintype α] [DecidableEq α] in
theorem load_swap (P Q : α → α → Bool) (x y : α) :
    load P Q x y = load Q P x y := add_comm _ _

omit [DecidableEq α] in
theorem load_sym (A : Good P) (B : Good Q) (x y : α) : load P Q x y = load P Q y x := by
  rw [load,load,A.sym,B.sym]

theorem saturated (A : Good P) (B : Good Q) {x : α} {S : Finset α}
    (size : S.card = 4) (hit : ∀ y ∈ S, Union P Q x y) :
    deg P x = 2 ∧ deg Q x = 2 ∧ ∀ y, load P Q x y = if y ∈ S then 1 else 0 := by
  have cap := (union_card A B x S hit).1
  rw [size] at cap
  norm_num at cap
  have a := A.small x
  have b := B.small x
  have e := subset_sum P x S
  have f := subset_sum Q x S
  refine ⟨by linarith,by linarith,fun y => ?_⟩
  by_cases k : y ∈ S
  · have L := (union_card A B x (S.erase y) (fun z hz =>
      hit z (Finset.mem_of_mem_erase hz))).1
    rw [Finset.card_erase_of_mem k,size] at L
    norm_num at L
    rw [← Finset.sum_erase_add _ _ k] at e f
    rw [load,ite_eq_left k]
    have le : bit (P x y) + bit (Q x y) ≤ 1 := by linarith
    apply le_antisymm le
    rcases hit y k with h|h
    · simpa [h,bit] using bit_nonneg (Q x y)
    · simpa [h,bit] using bit_nonneg (P x y)
  have miss : ¬ Union P Q x y := by
    intro hy
    have d := (union_card A B x (insert y S) (fun z hz =>
      (Finset.mem_insert.mp hz).elim (fun h => h.symm ▸ hy) (hit z))).2
    rw [Finset.card_insert_of_notMem k,size] at d
    omega
  simp only [Union,not_or,Bool.not_eq_true] at miss
  simp [load,miss.1,miss.2,k,bit]

structure Twins (P Q : α → α → Bool) (x y : α) : Prop where
  diff : x ≠ y
  first : deg P x = 2 ∧ deg P y = 2
  second : deg Q x = 2 ∧ deg Q y = 2
  edge : load P Q x y = 1
  common : ∀ z, z ≠ x → z ≠ y → load P Q x z = load P Q y z

namespace Twins
variable {x y : α} (d : Twins P Q x y)
include d

omit [DecidableEq α] in
theorem flip : Twins Q P x y where
  diff := d.diff
  first := d.second
  second := d.first
  edge := (load_swap _ _ _ _).trans d.edge
  common z zx zy := by rw [load_swap Q,load_swap Q, d.common z zx zy]

theorem swaps (A : Good P) (B : Good Q) (a b : α) :
    load P Q (Equiv.swap x y a) (Equiv.swap x y b) = load P Q a b := by
  have loop (z : α) : load P Q z z = 0 := by
    have e (R : α → α → Bool) (g : Good R) : R z z = false := by
      cases h : R z z
      · rfl
      exact (g.safe _ _ _ h h h).elim
    simp [load,e P A,e Q B,bit]
  by_cases ax : a = x
  · subst a
    by_cases bx : b = x
    · subst b; rw [loop,loop]
    by_cases by' : b = y
    · subst b; rw [Equiv.swap_apply_left,Equiv.swap_apply_right,load_sym A B]
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne bx by',d.common b bx by']
  by_cases ay : a = y
  · subst a
    by_cases bx : b = x
    · subst b; rw [Equiv.swap_apply_right,Equiv.swap_apply_left,load_sym A B]
    by_cases by' : b = y
    · subst b; rw [loop,loop]
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne bx by',d.common b bx by']
  rw [Equiv.swap_apply_of_ne_of_ne ax ay]
  by_cases bx : b = x
  · subst b
    rw [Equiv.swap_apply_left,load_sym A B a y,load_sym A B a x,d.common a ax ay]
  by_cases by' : b = y
  · subst b
    rw [Equiv.swap_apply_right,load_sym A B a x,load_sym A B a y,d.common a ax ay]
  rw [Equiv.swap_apply_of_ne_of_ne bx by']

theorem fixed_degree (a : α) : deg P (Equiv.swap x y a) = deg P a := by
  by_cases ax : a = x
  · subst a; rw [Equiv.swap_apply_left,d.first.1,d.first.2]
  by_cases ay : a = y
  · subst a; rw [Equiv.swap_apply_right,d.first.1,d.first.2]
  rw [Equiv.swap_apply_of_ne_of_ne ax ay]

theorem moves (A : Good P) (e : P x y = true)
    (fix : ∀ a b, P a b = P (Equiv.swap x y a) (Equiv.swap x y b)) : False := by
  have h : deg P x = 1 := by
    unfold deg
    rw [Finset.sum_eq_single y]
    · simp [e,bit]
    · intro z _ zy
      by_cases zx : z = x
      · subst z
        cases k : P x x
        · rfl
        exact (A.safe _ _ _ k k k).elim
      have f := fix x z
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne zx zy] at f
      cases k : P x z
      · rfl
      exact (A.safe _ _ _ e k (f.symm.trans k)).elim
    · simp
  linarith [d.first.1]

end Twins
end TriangleFree.Graph.Visible
