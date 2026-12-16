-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleChain

@[expose] public section

/-! Extract a square of a path from any chordless chain. Choose the vertex
common to each consecutive triple. Repeated choices would force a common
vertex of four consecutive triangles or one of three pairwise distant ones. -/
namespace TriangleFree.Graph.Visible

open Finset
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {T : ℕ → Finset α}
variable (C : Chain R T)
include C

theorem Chain.triple (i : ℕ) (hi : i+2 < 20) :
    ∃ x, x ∈ T i ∧ x ∈ T (i+1) ∧ x ∈ T (i+2) := by
  have sub : T i ∩ T (i+1) ∪ (T (i+1) ∩ T (i+2)) ⊆ T (i+1) := by
    intro x h
    rcases mem_union.mp h with h|h
    · exact (mem_inter.mp h).2
    · exact (mem_inter.mp h).1
  have size := card_le_card sub
  rw [C.card _ (by omega)] at size
  have eq := card_union_add_card_inter (T i ∩ T (i+1)) (T (i+1) ∩ T (i+2))
  rw [C.next i (by omega), C.next (i+1) hi] at eq
  have pos : 0 < ((T i ∩ T (i+1)) ∩ (T (i+1) ∩ T (i+2))).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  simp only [mem_inter] at hx
  exact ⟨x,hx.1.1,hx.2⟩

theorem Chain.track (_sym : ∀ x y, R x y → R y x) (_irr : ∀ x, ¬ R x x)
    (small : ∀ x (s : Finset α), (∀ y ∈ s, R x y) → s.card ≤ 4) :
    ∃ p, Track R p := by
  have ex (i : ℕ) : ∃ x, i < 14 → x ∈ T i ∧ x ∈ T (i+1) ∧ x ∈ T (i+2) := by
    by_cases h : i < 14
    · obtain ⟨x,hx⟩ := C.triple i (by omega)
      exact ⟨x, fun _ => hx⟩
    · obtain ⟨x,_⟩ := C.triple 0 (by omega)
      exact ⟨x, fun hi => (h hi).elim⟩
  let p (i : ℕ) := (ex i).choose
  have mem (i : ℕ) (hi : i < 14) : p i ∈ T i ∧ p i ∈ T (i+1) ∧ p i ∈ T (i+2) :=
    (ex i).choose_spec hi
  have ne (i j : ℕ) (h : i < j) (hj : j < 14) : p i ≠ p j := by
    intro eq
    obtain ⟨a,b,c⟩ := mem i (by omega)
    have d : p i ∈ T (j+2) := eq.symm ▸ (mem j hj).2.2
    by_cases k : j = i+1
    · subst j
      exact C.no_four small (by omega) a b c d
    · exact C.no_three_far small (by omega) (by omega) (by omega) a c d
  have inj (i j : ℕ) (hi : i < 14) (hj : j < 14) (e : p i = p j) : i = j := by
    by_contra h
    exact (lt_or_gt_of_ne h).elim (fun l => ne i j l hj e) (fun l => ne j i l hi e.symm)
  refine ⟨p, inj, ?_⟩
  intro i j hi hj h
  obtain ⟨diff,l,r⟩ := h
  have inside (u t : ℕ) (hu : u < 14) (lo : u ≤ t) (up : t ≤ u+2) : p u ∈ T t := by
    obtain ⟨a,b,c⟩ := mem u hu
    have e : t = u ∨ t = u+1 ∨ t = u+2 := by omega
    rcases e with rfl|rfl|rfl <;> assumption
  exact C.clique (max i j) (by omega)
    _ (inside i _ hi (by omega) (by omega))
    _ (inside j _ hj (by omega) (by omega)) (fun e => diff (inj i j hi hj e))

end TriangleFree.Graph.Visible
