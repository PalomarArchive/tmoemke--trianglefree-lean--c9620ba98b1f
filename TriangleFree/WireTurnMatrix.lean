-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignRealize

@[expose] public section

/-! Orient one component directly from its prescribed net and turns.
The choices outside the component do not enter the construction. -/
namespace TriangleFree.Signs
open Finset

theorem orient_component {A V : Type} [Fintype A] [Fintype V] (d : A → V → ℕ)
    (s : V → ℤ) (R : V → A → A → Prop) (e : ∀ i, Even (∑ v, d i v))
    (small : (univ.filter fun v => Odd (∑ i, d i v)).card ≤ 2)
    (net : Net (fun v => ∑ i, d i v) s) (hR : ∀ v, Prescription (R v)) :
    ∃ z : A → V → ℤ, (∀ i v, Odd (d i v) → z i v = 1 ∨ z i v = -1) ∧
      (∀ i v, ¬Odd (d i v) → z i v = 0) ∧ (∀ i, ∑ v, z i v = 0) ∧
      (∀ v, ∑ i, z i v = s v) ∧
      (∀ v i j, Odd (d i v) → Odd (d j v) → R v i j → z j v = -z i v) := by
  classical
  let π := fun _ : A => ()
  let D := fun (_ : Unit) v => ∑ i, d i v
  have E (c) : Even (∑ v, D c v) := by
    unfold D
    rw [sum_comm]
    exact sum_induction _ Even (fun _ _ => Even.add) (by decide) (fun i _ => e i)
  have eq (c) (v) : D c v = ∑ i with π i = c, d i v := by
    simp [π,D]
  obtain ⟨t,ht⟩ := matrix_signs _ _ (aug_row π d D e E) (aug_col π d D eq)
    (inside_pairs R hR)
  obtain ⟨k,unit,align⟩ := (take_net ht (.inr ())).flip net small
  refine ⟨fun i v => k * take π t (.inl i) v,?_,?_,?_,?_,?_⟩
  · intro i v h
    dsimp only
    rcases unit with a|a <;> rcases (take_net ht (.inl i)).active v h with b|b <;>
      rw [a,b] <;> decide
  · intro i v h
    dsimp only
    rw [(take_net ht (.inl i)).off v h,mul_zero]
  · intro i
    rw [← mul_sum,(take_net ht (.inl i)).balance,mul_zero]
  · intro v
    rw [← mul_sum,← align v,← take_sum ht () v]
    simp [π]
  · intro v i j hi hj p
    dsimp only
    rw [take_turn ht v i j hi hj rfl p,mul_neg]

end TriangleFree.Signs
