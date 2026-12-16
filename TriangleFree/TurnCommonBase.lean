-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase

@[expose] public section

/-! Edges in both colors consume one slot of each color at their two
ends. We separate all triangles meeting one of these ends. -/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]

structure Slim (P : Paint α) (F : Family α) : Prop where
  sym : ∀ x y, P x y = P y x
  cap : ∀ x a b c, a ≠ b → a ≠ c → b ≠ c →
    P x a = true → P x b = true → P x c = true → False
  safe : ∀ x y z, {x,y,z} ∈ F → P x y = true → P x z = true → P y z = true → False

namespace Common
variable {F : Family α} {P Q : Paint α} {x y z a b c : α}

def Both (P Q : Paint α) (x y : α) : Prop := P x y = true ∧ Q x y = true

def Touched (P Q : Paint α) (F : Family α) (x : α) : Prop :=
  ∃ y, Edge F x y ∧ Both P Q x y

noncomputable def clean (P Q : Paint α) (F : Family α) : Family α :=
  F.filter fun A => ∀ x ∈ A, ¬Touched P Q F x

def forced (P Q : Paint α) (F : Family α) : Plan α := fun x y z =>
  {x,y,z} ∈ F ∧ P x y ≠ Q x y ∧ P x z ≠ Q x z ∧ P x y ≠ P x z ∧
    (Touched P Q F x ∨ Both P Q y z)

omit [DecidableEq α] in
theorem exclusive (inc : ∀ x y, Edge F x y → P x y = true ∨ Q x y = true)
    (e : Edge F x y) (h : ¬ Both P Q x y) : P x y ≠ Q x y := by
  intro eq
  rcases inc x y e with p|q
  · exact h ⟨p,eq ▸ p⟩
  · exact h ⟨eq.symm ▸ q,q⟩

omit [DecidableEq α] in
theorem other (h : P x y ≠ Q x y) (a : P x y = false) : Q x y = true := by
  cases b : Q x y
  · exact (h (a.trans b.symm)).elim
  · rfl

theorem distinct (sz : ∀ A ∈ F, A.card = 3) (t : {x,y,z} ∈ F) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have n := sz _ t
  have two (i j : α) : ({i,j} : Finset α).card < 3 := by
    have := card_insert_le i ({j} : Finset α)
    rw [card_singleton] at this
    omega
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp only [insert_idem] at n
    exact (two x z).ne n
  · rintro rfl
    rw [insert_comm,insert_eq_of_mem (mem_singleton_self x)] at n
    exact (two y x).ne n
  · rintro rfl
    rw [insert_eq_of_mem (mem_singleton_self y)] at n
    exact (two x y).ne n

theorem proper (p : Slim P F) (q : Slim Q F) (sz : ∀ A ∈ F, A.card = 3)
    (inc : ∀ x y, Edge F x y → P x y = true ∨ Q x y = true) :
    Proper P (clean P Q F) := by
  have cold (u v) (e : Edge (clean P Q F) u v) : P u v ≠ Q u v := by
    obtain ⟨ne,A,h,uA,vA⟩ := e
    obtain ⟨t,c⟩ := mem_filter.mp h
    have old : Edge F u v := ⟨ne,A,t,uA,vA⟩
    exact exclusive inc old (fun h => c u uA ⟨v,old,h⟩)
  refine ⟨p.sym,fun _ h => sz _ (mem_filter.mp h).1,?_,?_⟩
  · intro x y z h e g
    have t := (mem_filter.mp h).1
    obtain ⟨xy,xz,yz⟩ := distinct sz t
    cases a : P x y
    · exact q.safe _ _ _ t (other (cold _ _ ⟨xy,_,h,by simp,by simp⟩) a)
        (other (cold _ _ ⟨xz,_,h,by simp,by simp⟩) (e.symm.trans a))
        (other (cold _ _ ⟨yz,_,h,by simp,by simp⟩) (g.symm.trans a))
    · exact p.safe _ _ _ t a (e.symm.trans a) (g.symm.trans a)
  · intro x a b c ea eb ec ab ac bc h g
    cases eq : P x a
    · exact q.cap _ _ _ _ ab ac bc (other (cold _ _ ea) eq)
        (other (cold _ _ eb) (h.symm.trans eq)) (other (cold _ _ ec) (g.symm.trans eq))
    · exact p.cap _ _ _ _ ab ac bc eq (h.symm.trans eq) (g.symm.trans eq)

end Common
end TriangleFree.Turn
