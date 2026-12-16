-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleChain

@[expose] public section

/-! A common intersection vertex can have at most four neighbors.
Four consecutive triangles around it would already need five. -/
namespace TriangleFree.Graph.Visible

open Finset
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {T : ℕ → Finset α}

def Hub (R : α → α → Prop) (x : α) (s : Finset α) : Prop :=
  ∀ y ∈ s, y = x ∨ R x y

theorem Hub.union {x : α} {A B : Finset α} (ha : Hub R x A) (hb : Hub R x B) :
    Hub R x (A ∪ B) := by
  intro y hy
  exact (mem_union.mp hy).elim (ha y) (hb y)

theorem Hub.bound {x : α} {s : Finset α} (H : Hub R x s)
    (small : ∀ x (s : Finset α), (∀ y ∈ s, R x y) → s.card ≤ 4) :
    s.card ≤ 5 := by
  have bound := small x (s.erase x) fun y hy =>
    (H y (mem_erase.mp hy).2).resolve_left (mem_erase.mp hy).1
  have := card_le_card (show s ⊆ insert x (s.erase x) by simp)
  have := card_insert_le x (s.erase x)
  omega

variable (C : Chain R T)
include C

theorem Chain.hub {i : ℕ} (hi : i < 20) {x : α} (hx : x ∈ T i) : Hub R x (T i) := by
  intro y hy
  exact or_iff_not_imp_left.mpr fun ne => C.clique i hi x hx y hy (Ne.symm ne)

theorem Chain.only {i j : ℕ} (h : i+1 < j) (hj : j < 20)
    {x y : α} (xi : x ∈ T i) (xj : x ∈ T j) (yi : y ∈ T i) (yj : y ∈ T j) :
    y = x :=
  card_le_one_iff.mp (C.far i j h hj) (mem_inter.mpr ⟨yi,yj⟩) (mem_inter.mpr ⟨xi,xj⟩)

theorem Chain.no_four (small : ∀ x (s : Finset α), (∀ y ∈ s, R x y) → s.card ≤ 4)
    {i : ℕ} (hi : i+3 < 20) {x : α} (a : x ∈ T i) (b : x ∈ T (i+1))
    (c : x ∈ T (i+2)) (d : x ∈ T (i+3)) : False := by
  have sub : (T i ∪ T (i+1)) ∩ (T (i+2) ∪ T (i+3)) ⊆ T (i+1) ∩ T (i+2) := by
    intro y hy
    obtain ⟨l,r⟩ := mem_inter.mp hy
    have same : y = x → y ∈ T (i+1) ∩ T (i+2) := fun e => e.symm ▸ mem_inter.mpr ⟨b,c⟩
    rcases mem_union.mp l with l|l <;> rcases mem_union.mp r with r|r
    · exact same (C.only (by omega) (by omega) a c l r)
    · exact same (C.only (by omega) (by omega) a d l r)
    · exact mem_inter.mpr ⟨l,r⟩
    · exact same (C.only (by omega) (by omega) b d l r)
  have size := (((C.hub (by omega) a).union (C.hub (by omega) b)).union
    ((C.hub (by omega) c).union (C.hub hi d))).bound small
  have inter := (card_le_card sub).trans (C.next (i+1) (by omega)).le
  have e := card_union_add_card_inter (T i ∪ T (i+1)) (T (i+2) ∪ T (i+3))
  have pair (j : ℕ) (hj : j+1 < 20) : (T j ∪ T (j+1)).card = 4 := by
    have h := card_union_add_card_inter (T j) (T (j+1))
    rw [C.next j hj, C.card j (by omega), C.card _ hj] at h
    omega
  rw [pair i (by omega), pair (i+2) hi] at e
  omega

theorem Chain.no_three_far (small : ∀ x (s : Finset α), (∀ y ∈ s, R x y) → s.card ≤ 4)
    {i j l : ℕ} (h : i+1 < j) (t : j+1 < l) (hl : l < 20)
    {x : α} (a : x ∈ T i) (b : x ∈ T j) (c : x ∈ T l) : False := by
  have sub : (T i ∪ T j) ∩ T l ⊆ {x} := by
    intro y hy
    obtain ⟨left,right⟩ := mem_inter.mp hy
    apply mem_singleton.mpr
    rcases mem_union.mp left with y₁|y₂
    · exact C.only (by omega) hl a c y₁ right
    · exact C.only t hl b c y₂ right
  have size := (((C.hub (by omega) a).union (C.hub (by omega) b)).union
    (C.hub hl c)).bound small
  have inter := card_le_card sub
  rw [card_singleton] at inter
  have e := card_union_add_card_inter (T i ∪ T j) (T l)
  have f := card_union_add_card_inter (T i) (T j)
  rw [C.card _ hl] at e
  rw [C.card _ (by omega), C.card _ (by omega)] at f
  have := C.far i j h (by omega)
  omega

end TriangleFree.Graph.Visible
