-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.CellsList
public import BitMatch.ScreenTime

@[expose] public section

/-! Quantifiers, cardinalities and signed sums over unary addresses. -/
namespace BitMatch.Scan
open Finset

@[simp] theorem all_range (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  rw [enum_fin]
  simp only [List.all_map, List.all_eq_true, List.mem_finRange, true_implies, Function.comp_apply]

@[simp] theorem any_range (n : ℕ) (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ i : Fin n, f i.val = true := by
  rw [enum_fin]
  simp only [List.any_map, List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply]

@[simp] theorem card_range (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = (univ.filter fun i : Fin n => f i.val = true).card := by
  rw [enum_fin, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

@[simp] theorem sum_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [enum_fin, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = univ by ext; simp]
  rfl

@[simp] theorem ofFn_at {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (a : α) :
    (List.ofFn f).getD i.val a = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem imp_test (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> simp

theorem no_test (x : Bool) : (!x) = true ↔ ¬x = true := by
  cases x <;> simp

end BitMatch.Scan
