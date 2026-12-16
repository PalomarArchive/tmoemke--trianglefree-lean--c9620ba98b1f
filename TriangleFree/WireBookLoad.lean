-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireBook

@[expose] public section

/-! Loads and scores are read directly from the pins. These formulas
apply to every assignment, irrespective of feasibility or parity. -/
namespace TriangleFree.Wiring.BookPanel
open Finset
open scoped Classical
variable {n m : ℕ} (D : BookPanel n m)

def slots (X : D.net.State) (i : ↥D.T) : ℕ :=
  ∑ b : Fin 2, (X (.inr i) (Fin.natAdd m b)).toNat

theorem slots_le (X : D.net.State) (i : ↥D.T) : D.slots X i ≤ 2 := by
  refine le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
  intro b _
  cases X (.inr i) (Fin.natAdd m b) <;> decide

private theorem book_loc (u i : Fin n) :
    (if u ∈ D.T then none else some u) = some i ↔ u = i ∧ i ∉ D.T := by
  by_cases hu : u ∈ D.T
  · simp [hu]
    rintro rfl
    exact hu
  simp [hu]
  rintro rfl
  exact hu

private theorem book_load (X : D.net.State) (e : ↥D.E) (i : Fin n) :
    (∑ j : Fin (n+n), if D.loc (.inl e) j = some i then bit (X (.inl e) j) else 0) =
      if i ∈ D.T then 0 else (Forest.Tag.units (Fin.append id id) (X (.inl e)) i : ℚ) := by
  rw [Fin.sum_univ_add]
  by_cases hi : i ∈ D.T <;>
    simp only [loc,Fin.append_left,Fin.append_right,D.book_loc,hi,not_true_eq_false,
      not_false_eq_true,and_false,and_true,↓reduceIte,sum_const_zero,add_zero,
      sum_ite_eq',mem_univ,Graph.Visible.bit_nat]
  exact_mod_cast (Forest.Tag.units_pair (n := n) (X (.inl e)) i).symm

private theorem hub_load (X : D.net.State) (u : ↥D.T) (i : Fin n) :
    (∑ j : Fin (m+2), if D.loc (.inr u) j = some i then bit (X (.inr u) j) else 0) =
      if u.val = i then (D.slots X u : ℚ) else 0 := by
  rw [Fin.sum_univ_add]
  by_cases h : u.val = i <;>
    simp only [loc,Fin.append_left,Fin.append_right,Option.some.injEq,h,reduceCtorEq,
      ↓reduceIte,sum_const_zero,zero_add,slots,Nat.cast_sum,Graph.Visible.bit_nat]

private theorem load_eq (X : D.net.State) (i : Fin n) :
    D.net.load X i =
      (∑ e : ↥D.E, if i ∈ D.T then 0 else
        (Forest.Tag.units (Fin.append id id) (X (.inl e)) i : ℚ)) +
      ∑ u : ↥D.T, if u.val = i then (D.slots X u : ℚ) else 0 := by
  change (∑ u : ↥D.E ⊕ ↥D.T, ∑ j : Fin (D.cell u).width,
    if D.loc u j = some i then bit (X u j) else 0) = _
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_congr rfl fun e _ => D.book_load X e i)
    (sum_congr rfl fun u _ => D.hub_load X u i)

theorem load_hub (X : D.net.State) (i : ↥D.T) : D.net.load X i.val = (D.slots X i : ℚ) := by
  rw [D.load_eq]
  simp only [i.property,↓reduceIte,sum_const_zero,zero_add,Subtype.val_inj,
    sum_ite_eq',mem_univ]

theorem load_tip (X : D.net.State) {i : Fin n} (hi : i ∉ D.T) :
    D.net.load X i = ∑ e : ↥D.E, (Forest.Tag.units (Fin.append id id) (X (.inl e)) i : ℚ) := by
  have ne (u : ↥D.T) : u.val ≠ i := fun h => hi (h ▸ u.property)
  rw [D.load_eq]
  simp only [hi,ne,↓reduceIte,sum_const_zero,add_zero]

theorem score_eq (X : D.net.State) :
    D.net.score X = (∑ i : ↥D.T, D.rate i.val * (D.slots X i : ℚ)) +
      ∑ e : ↥D.E, D.F e (X (.inl e)) := by
  change (∑ u : ↥D.E ⊕ ↥D.T, (D.cell u).F (X u)) = _
  rw [Fintype.sum_sum_type,add_comm]
  refine congrArg (· + ∑ e : ↥D.E, D.F e (X (.inl e))) (sum_congr rfl ?_)
  intro i _
  change (∑ j : Fin (m+2), D.prices i.val j * bit (X (.inr i) j)) = _
  rw [Fin.sum_univ_add]
  simp only [prices,Fin.append_left,Fin.append_right,zero_mul,sum_const_zero,zero_add,
    slots,Nat.cast_sum,mul_sum,Graph.Visible.bit_nat]

end TriangleFree.Wiring.BookPanel
