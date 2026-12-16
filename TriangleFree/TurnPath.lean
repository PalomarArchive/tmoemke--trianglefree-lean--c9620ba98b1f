-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Binary
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! A turn joins the end of one directed edge to the beginning of another.
A trail is a component of these joins. Its unmatched ends, if present, are
unique. The one-edge case allows the start and finish to coincide. -/
namespace TriangleFree.TurnPath
open Relation
variable {α : Type*} {S : α → α → Prop} {i j : α}

structure Partial (S : α → α → Prop) : Prop where
  succ : ∀ ⦃i j k⦄, S i j → S i k → j = k
  pred : ∀ ⦃i j k⦄, S j i → S k i → j = k

def Start (S : α → α → Prop) (i : α) := ∀ j, ¬ S j i
def Finish (S : α → α → Prop) (i : α) := ∀ j, ¬ S i j

noncomputable def tag (S : α → α → Prop) (i : α) : α :=
  Quotient.out (Quotient.mk (EqvGen.setoid S) i)

theorem tag_eq (S : α → α → Prop) (i j : α) : tag S i = tag S j ↔ EqvGen S i j := by
  let q := Quotient.mk (EqvGen.setoid S)
  constructor
  · intro eq
    have e : q i = q j := (Quotient.out_eq (q i)).symm.trans
      ((congrArg q eq).trans (Quotient.out_eq (q j)))
    exact Quotient.exact e
  intro rel
  exact congrArg Quotient.out (show q i = q j from Quotient.sound rel)

theorem tag_step (h : S i j) : tag S i = tag S j := (tag_eq S _ _).mpr (.rel _ _ h)

theorem tag_tag (S : α → α → Prop) (i : α) : tag S (tag S i) = tag S i :=
  congrArg Quotient.out (Quotient.out_eq (Quotient.mk (EqvGen.setoid S) i))

theorem Partial.reverse (h : Partial S) : Partial (Function.swap S) := ⟨h.pred,h.succ⟩

theorem Partial.from_start (h : Partial S) (hi : Start S i) (path : EqvGen S i j) :
    ReflTransGen S i j := by
  rw [← EqvGen.reflTransGen_symmGen] at path
  induction path with
  | refl => exact .refl
  | @tail x y _ step ih =>
    rcases step with s|s
    · exact ih.tail s
    cases ih with
    | refl => exact (hi _ s).elim
    | tail pre last => exact h.pred last s ▸ pre

theorem Partial.to_finish (h : Partial S) (hj : Finish S j) (path : EqvGen S i j) :
    ReflTransGen S i j := by
  apply reflTransGen_swap.mp
  apply h.reverse.from_start hj
  rw [← EqvGen.reflTransGen_symmGen, symmGen_swap, EqvGen.reflTransGen_symmGen]
  exact .symm _ _ path

theorem Partial.unique_start (h : Partial S) (eq : tag S i = tag S j)
    (hi : Start S i) (hj : Start S j) : i = j := by
  cases h.from_start hi ((tag_eq S i j).mp eq) with
  | refl => rfl
  | tail _ step => exact (hj _ step).elim

theorem Partial.unique_finish (h : Partial S) (eq : tag S i = tag S j)
    (hi : Finish S i) (hj : Finish S j) : i = j := by
  rcases (h.to_finish hj ((tag_eq S i j).mp eq)).cases_head with eq'|⟨_,first,_⟩
  · exact eq'
  exact (hi _ first).elim

variable [Finite α]

/-- On a finite union of components, if every element has a predecessor,
the predecessor map is a permutation. -/
theorem Partial.complete (h : Partial S) (P : α → Prop)
    (closed : ∀ ⦃i j⦄, S i j → P j → P i)
    (full : ∀ i, P i → ¬ Start S i) : ∀ i, P i → ¬ Finish S i := by
  classical
  have pred (i : Subtype P) : ∃ j : Subtype P, S j i := by
    by_contra miss
    exact full _ i.property fun j hj => miss ⟨⟨j,closed hj i.property⟩,hj⟩
  choose p hp using pred
  have inj : Function.Injective p := by
    intro i j eq
    exact Subtype.ext (h.succ (hp i) (by rw [eq]; exact hp j))
  intro i hi endHere
  obtain ⟨j,eq⟩ := Finite.surjective_of_injective inj ⟨i,hi⟩
  exact endHere j (by have a := hp j; rw [eq] at a; exact a)

theorem Partial.ends (h : Partial S) (k : α) :
    ((∀ i, tag S i = k → ¬ Start S i) ∧ (∀ i, tag S i = k → ¬ Finish S i)) ∨
    ((∃! i, tag S i = k ∧ Start S i) ∧ (∃! i, tag S i = k ∧ Finish S i)) := by
  by_cases first : ∃ i, tag S i = k ∧ Start S i
  · obtain ⟨i,eq,hi⟩ := first
    right
    refine ⟨⟨i,⟨eq,hi⟩,fun j hj => h.unique_start (hj.1.trans eq.symm) hj.2 hi⟩,?_⟩
    have last : ∃ j, tag S j = k ∧ Finish S j := by
      by_contra no
      exact h.reverse.complete (fun j => tag S j = k) (fun _ _ s => (tag_step (S := S) s).symm.trans)
        (fun j hj fin => no ⟨j,hj,fin⟩) i eq hi
    obtain ⟨j,ej,hj⟩ := last
    exact ⟨j,⟨ej,hj⟩,fun u hu => h.unique_finish (hu.1.trans ej.symm) hu.2 hj⟩
  left
  have no : ∀ i, tag S i = k → ¬ Start S i := fun i hi s => first ⟨i,hi,s⟩
  exact ⟨no,h.complete (fun j => tag S j = k) (fun _ _ s => (tag_step s).trans) no⟩

end TriangleFree.TurnPath
