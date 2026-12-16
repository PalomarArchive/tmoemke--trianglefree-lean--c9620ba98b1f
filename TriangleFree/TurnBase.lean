-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleEar
public import TriangleFree.SignPair

@[expose] public section

/-! A turn at x uses xy and xz. The set of required triangles need
not include all the triangles on the available edges. -/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]

abbrev Family (α : Type) := Finset (Finset α)
abbrev Paint (α : Type) := α → α → Bool
abbrev Plan (α : Type) := α → α → α → Prop

def Edge (F : Family α) (x y : α) : Prop :=
  x ≠ y ∧ ∃ A ∈ F, x ∈ A ∧ y ∈ A

def Hits (r : Plan α) (A : Finset α) : Prop :=
  ∃ x y z, A = {x,y,z} ∧ r x y z

structure Uses (P : Paint α) (F : Family α) (r : Plan α) : Prop where
  pairs : ∀ x, Signs.Prescription (r x)
  good : ∀ x y z, r x y z → {x,y,z} ∈ F ∧ P x y ≠ P x z

def Cover (P : Paint α) (F : Family α) : Prop :=
  ∃ r, Uses P F r ∧ ∀ A ∈ F, Hits r A

structure Proper (P : Paint α) (F : Family α) : Prop where
  sym : ∀ x y, P x y = P y x
  size : ∀ A ∈ F, A.card = 3
  mixed : ∀ x y z, {x,y,z} ∈ F → P x y = P x z → P x y ≠ P y z
  cap : ∀ x a b c, Edge F x a → Edge F x b → Edge F x c →
    a ≠ b → a ≠ c → b ≠ c → P x a = P x b → P x a ≠ P x c

structure Bad (P : Paint α) (F : Family α) : Prop extends Proper P F where
  fail : ¬ Cover P F
  less : ∀ D, D ⊂ F → Cover P D

variable {F : Family α} {P : Paint α} {x y z : α}

omit [DecidableEq α] in
theorem Edge.symm (e : Edge F x y) : Edge F y x := by
  obtain ⟨ne,A,h,u,v⟩ := e
  exact ⟨ne.symm,A,h,v,u⟩

theorem Proper.triple (p : Proper P F) (t : {x,y,z} ∈ F) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have q := p.size _ t
  have two (a b : α) : ({a,b} : Finset α).card < 3 := by
    have := card_insert_le a ({b} : Finset α)
    rw [card_singleton] at this
    omega
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp only [insert_idem] at q
    exact (two x z).ne q
  · rintro rfl
    rw [insert_comm,insert_eq_of_mem (mem_singleton_self x)] at q
    exact (two y x).ne q
  · rintro rfl
    rw [insert_eq_of_mem (mem_singleton_self y)] at q
    exact (two x y).ne q

theorem Proper.edges (p : Proper P F) (t : {x,y,z} ∈ F) :
    Edge F x y ∧ Edge F x z ∧ Edge F y z := by
  obtain ⟨a,b,c⟩ := p.triple t
  exact ⟨⟨a,_,t,by simp,by simp⟩,⟨b,_,t,by simp,by simp⟩,⟨c,_,t,by simp,by simp⟩⟩

end TriangleFree.Turn
