-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleStar
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Encode any bounded transcript by a list of slots with optional entries. -/
namespace TriangleFree

theorem Query.small_card_le (α : Type) [DecidableEq α] [Fintype α] (k : ℕ) :
    Fintype.card {s : Finset α // s.card ≤ k} ≤ (Fintype.card α + 1)^k := by
  let code (s : {s : Finset α // s.card ≤ k}) (i : Fin k) : Option α :=
    if h : i.val < s.val.card then some ((s.val.equivFin.symm ⟨i.val,h⟩).val) else none
  have mem (s : {s : Finset α // s.card ≤ k}) (x : α) :
      x ∈ s.val ↔ ∃ i, code s i = some x := by
    constructor
    · intro hx
      let i := s.val.equivFin ⟨x,hx⟩
      refine ⟨Fin.castLE s.property i, ?_⟩
      have hi : (Fin.castLE s.property i).val < s.val.card := i.isLt
      rw [show code s (Fin.castLE s.property i) =
          some (s.val.equivFin.symm i).val from dite_eq_left hi]
      simp [i]
    · rintro ⟨i,hi⟩
      dsimp only [code] at hi
      split at hi
      · exact Option.some.inj hi ▸ (s.val.equivFin.symm ⟨i.val,by assumption⟩).property
      · contradiction
  have inj : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    ext x
    rw [mem s, mem t, h]
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    using Fintype.card_le_of_injective code inj

theorem Graph.star_card_le (m : ℕ) :
    Fintype.card (Graph.Star m) ≤ (m+1)^4 * 4 * 3^8 := by
  have bound : Fintype.card (Graph.Small m) ≤ (m+1)^2 := by
    simpa only [Fintype.card_fin] using Query.small_card_le (Fin m) 2
  simp only [Graph.Star, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ (m+1)^2 * ((m+1)^2 * (2 * (2 * 3^8))) :=
      Nat.mul_le_mul bound (Nat.mul_le_mul_right _ bound)
    _ = _ := by ring

end TriangleFree
