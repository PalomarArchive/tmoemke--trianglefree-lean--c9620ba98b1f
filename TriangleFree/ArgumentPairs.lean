-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ArgumentBase

@[expose] public section

namespace TriangleFree.Forest
open Finset Graph
variable {n m : ℕ} {G : Graph n m} {β : Type}
    {ι : Type} [DecidableEq ι] {i j : ι} {A : Finset ι} {C : Finset (ι × ι)}
    {T : Finset (Fin n)} {x y : Word m × β} {P : Model G β}

/-- Ordered representatives of the pairs, with each argument used once. -/
inductive Pairing : Finset ι → Finset (ι × ι) → Prop
  | empty : Pairing ∅ ∅
  | more {i j : ι} {A : Finset ι} {C : Finset (ι × ι)} (h : Pairing A C)
      (ne : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) :
      Pairing (insert i (insert j A)) (insert (i,j) C)

theorem Pairing.ends (h : Pairing A C) (ij : (i,j) ∈ C) : i ∈ A ∧ j ∈ A ∧ i ≠ j := by
  induction h with
  | empty => simp at ij
  | @more a b A C _ ne _ _ ih =>
    rcases mem_insert.mp ij with eq | mem
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [ne]
    · obtain ⟨hi,hj,diff⟩ := ih mem
      exact ⟨mem_insert_of_mem (mem_insert_of_mem hi),mem_insert_of_mem (mem_insert_of_mem hj),diff⟩

theorem Pairing.total {α : Type} [AddCommMonoid α] (h : Pairing A C) (g : ι → α) :
    (∑ q ∈ C, (g q.1 + g q.2)) = ∑ t ∈ A, g t := by
  induction h with
  | empty => simp
  | @more i j A C old ne hi hj ih =>
    have out : (i,j) ∉ C := fun mem => hi (old.ends mem).1
    rw [sum_insert out,sum_insert (by simp [ne,hi]),sum_insert hj,ih,add_assoc]

def Blank (F : Finset (Fin m)) (X : Word m) : Prop := ∀ e ∈ F, X e = false

def Meets (G : Graph n m) (T : Finset (Fin n)) (F : Finset (Fin m)) : Prop :=
  ∀ e ∈ F, (G.edge e).1 ∈ T ∨ (G.edge e).2 ∈ T

variable {F : Finset (Fin m)}

omit [DecidableEq ι] in
theorem Model.blank_deleted (hx : P.Valid (del T) x) (touch : Meets G T F) : Blank F x.1 := by
  intro e h
  rcases touch e h with hu|hv
  · exact (G.links_edge e).absent (P.deleted hx (by simp [del,hu]))
  · exact (G.links_edge e).symm.absent (P.deleted hx (by simp [del,hv]))

omit [DecidableEq ι] in
theorem Blank.both {u v : Word m × β} (hx : Blank F x.1) (hy : Blank F y.1)
    (keep : ∀ e, x.1 e = false → y.1 e = false → u.1 e = false ∧ v.1 e = false) :
    Blank F u.1 ∧ Blank F v.1 :=
  ⟨fun e h => (keep e (hx e h) (hy e h)).1,fun e h => (keep e (hx e h) (hy e h)).2⟩

end TriangleFree.Forest
