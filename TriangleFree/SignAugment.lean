-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignMatrix
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
Preserving fixed turns inside components. Replace each site by its copies
inside all components. Add a row for each component with precisely its
degree sequence. Each new column has even total degree and each added row
has just the desired two odd ends, or none.
-/
namespace TriangleFree.Signs
open Finset
variable {A C V : Type*} [DecidableEq C] (π : A → C)
    (d : A → V → ℕ) (D : C → V → ℕ) (R : V → A → A → Prop)

def aug (a : A ⊕ C) (x : C × V) : ℕ :=
  if Sum.elim π id a = x.1 then Sum.elim d D a x.2 else 0

def inside (x : C × V) (a b : A ⊕ C) : Prop :=
  match a, b with
  | .inl i, .inl j => R x.2 i j
  | _, _ => False

omit [DecidableEq C] in
theorem inside_pairs (hR : ∀ v, Prescription (R v)) (x : C × V) :
    Prescription (inside R x) := by
  constructor
  · rintro (a|a) (b|b) h
    · exact (hR _).swap h
    all_goals exact False.elim h
  · rintro (a|a) (b|b) h
    · exact fun eq => (hR _).free h (Sum.inl.inj eq)
    all_goals exact False.elim h
  · rintro (a|a) (b|b) (c|c) h k
    · exact congrArg Sum.inl ((hR _).unique h k)
    all_goals first | exact False.elim h | exact False.elim k

variable [Fintype A] [Fintype C] [Fintype V]

omit [Fintype A] in
theorem aug_row (e : ∀ i, Even (∑ v, d i v)) (E : ∀ c, Even (∑ v, D c v))
    (a : A ⊕ C) : Even (∑ x, aug π d D a x) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [aug,sum_ite_eq,mem_univ,ite_true]
  cases a with
  | inl i => exact e i
  | inr c => exact E c

omit [Fintype V] in
theorem aug_col (eq : ∀ c v, D c v = ∑ i with π i = c, d i v)
    (x : C × V) : Even (∑ a, aug π d D a x) := by
  rw [Fintype.sum_sum_type]
  change Even ((∑ i, if π i = x.1 then d i x.2 else 0) +
    ∑ c, if c = x.1 then D c x.2 else 0)
  rw [sum_ite_eq',ite_eq_left (mem_univ _),← sum_filter, ← eq]
  exact ⟨_,rfl⟩

def take (t : A ⊕ C → C × V → ℤ) (a : A ⊕ C) (v : V) : ℤ :=
  t a (Sum.elim π id a, v)

variable {π d D R} {t : A ⊕ C → C × V → ℤ}

structure Net (f : V → ℕ) (z : V → ℤ) : Prop where
  active : ∀ v, Odd (f v) → z v = 1 ∨ z v = -1
  off : ∀ v, ¬Odd (f v) → z v = 0
  balance : ∑ v, z v = 0

theorem split_aug (h : Labeling (aug π d D) (inside R) t)
    (a : A ⊕ C) (c : C) (v : V) :
    t a (c,v) = if Sum.elim π id a = c then take π t a v else 0 := by
  split
  next eq => rw [← eq,take]
  next ne => exact h.off a (c,v) (by simp [aug,ne])

theorem take_net (h : Labeling (aug π d D) (inside R) t) (a : A ⊕ C) :
    Net (Sum.elim d D a) (take π t a) := by
  constructor
  · intro v hv
    exact h.active _ _ (by simpa only [aug,ite_true])
  · intro v hv
    exact h.off _ _ (by simpa only [aug,ite_true])
  · have eq := h.row a
    rw [Fintype.sum_prod_type,sum_comm] at eq
    simpa only [split_aug h,sum_ite_eq,mem_univ,ite_true] using eq

theorem take_sum (h : Labeling (aug π d D) (inside R) t) (c : C) (v : V) :
    ∑ i with π i = c, take π t (.inl i) v = -take π t (.inr c) v := by
  have eq := h.col (c,v)
  rw [Fintype.sum_sum_type] at eq
  simp only [split_aug h] at eq
  change (∑ i, if π i = c then take π t (.inl i) v else 0) +
    (∑ u, if u = c then take π t (.inr u) v else 0) = 0 at eq
  rw [sum_ite_eq',ite_eq_left (mem_univ _)] at eq
  rw [sum_filter]
  exact eq_neg_of_add_eq_zero_left eq

theorem take_turn (h : Labeling (aug π d D) (inside R) t)
    (v : V) (i j : A) (hi : Odd (d i v)) (hj : Odd (d j v))
    (hπ : π i = π j) (pair : R v i j) :
    take π t (.inl j) v = -take π t (.inl i) v := by
  simp only [take, Sum.elim_inl, hπ]
  exact h.force (π j,v) _ _ (by simp only [aug,Sum.elim_inl,hπ,ite_true]; exact hi)
    (by simp only [aug,Sum.elim_inl,ite_true]; exact hj) pair

end TriangleFree.Signs
