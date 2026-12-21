-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Cells
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Canonical ordered representations of sets and products. The key
point is that the bounded generator starts with a duplicate-free list.
Filtering by membership in one of its sublists recovers the exact list. -/
namespace BitMatch

section
variable {α β γ δ : Type}

theorem enum_fin (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i h g
  simp

theorem enum_product (xs : List α) (ys : List β) (f : α → γ) (g : β → δ) :
    (xs.map f).product (ys.map g) = (xs.product ys).map (fun p => (f p.1,g p.2)) := by
  simp only [List.product, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem enum_sublists (k : ℕ) (xs : List α) (f : α → β) :
    List.sublistsLen k (xs.map f) = (List.sublistsLen k xs).map (List.map f) := by
  induction xs generalizing k with
  | nil => cases k <;> simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, List.map_append, ih,
        List.map_map, Function.comp_def]

variable [DecidableEq α]

theorem enum_filter {xs ys : List α} (nd : xs.Nodup) (sub : ys.Sublist xs) :
    xs.filter (fun x => decide (x ∈ ys.toFinset)) = ys := by
  induction sub with
  | slnil => rfl
  | @cons ys xs a sub ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    have nay : a ∉ ys := fun h => na (sub.subset h)
    simpa only [List.filter_cons, List.mem_toFinset, nay, decide_false, Bool.false_eq_true,
      ite_false] using ih nd
  | @cons_cons ys xs a _ ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    have tail : xs.filter (fun x => decide (x ∈ (a :: ys).toFinset)) =
        xs.filter (fun x => decide (x ∈ ys.toFinset)) := by
      apply List.filter_congr
      intro x hx
      have ne : x ≠ a := fun e => na (e ▸ hx)
      simp [ne]
    rw [List.filter_cons, tail, ih nd, ite_eq_left (by simp)]

theorem enum_bounded (k : ℕ) {xs : List α} (nd : xs.Nodup) (f : α → β) :
    bounded k (xs.map f) =
      ((List.range (k+1)).flatMap fun r => (List.sublistsLen r xs).map List.toFinset).map
        (fun s => (xs.filter fun x => decide (x ∈ s)).map f) := by
  simp only [bounded, List.map_flatMap, List.map_map, enum_sublists]
  congr 1
  funext r
  exact List.map_congr_left fun ys h =>
    congrArg (List.map f) (enum_filter nd (List.mem_sublistsLen.mp h).1).symm

theorem enum_mem {xs : List α} (all : ∀ a, a ∈ xs) {f : α → β} (inj : Function.Injective f)
    (s : Finset α) (x : α) :
    f x ∈ (xs.filter fun a => decide (a ∈ s)).map f ↔ x ∈ s := by
  simp only [List.mem_map, List.mem_filter, all, true_and, decide_eq_true_eq, inj.eq_iff,
    exists_eq_right]

theorem enum_size {xs : List α} (all : ∀ a, a ∈ xs) (nd : xs.Nodup)
    (f : α → β) (s : Finset α) :
    ((xs.filter fun a => decide (a ∈ s)).map f).length = s.card := by
  have eq : (xs.filter fun a => decide (a ∈ s)).toFinset = s := by
    ext x
    simp [all]
  rw [List.length_map, ← List.toFinset_card_of_nodup (nd.filter _), eq]

end
end BitMatch
