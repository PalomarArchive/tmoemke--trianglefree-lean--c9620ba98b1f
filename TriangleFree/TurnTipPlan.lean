-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase

@[expose] public section

/-! The repair on a spine with three distinct tips. The six proposed
turns only use the two hubs or edges incident to one of them. -/
namespace TriangleFree.Turn.Tip

variable {α : Type}

def pair (x y i j : α) : Prop := (i = x ∧ j = y) ∨ (i = y ∧ j = x)

def repair (x a b c d : α) : Plan α := fun i j k =>
  (i = a ∧ (pair x b j k ∨ pair c d j k)) ∨
  (i = b ∧ (pair x a j k ∨ pair c d j k)) ∨
  ((i = c ∨ i = d) ∧ pair a b j k)

structure Distinct (x a b c d : α) : Prop where
  xa : x ≠ a
  xb : x ≠ b
  xc : x ≠ c
  xd : x ≠ d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable {x a b c d : α}

theorem pairs (g : Distinct x a b c d) (i : α) :
    Signs.Prescription (repair x a b c d i) := by
  obtain ⟨xa,xb,xc,xd,ab,ac,ad,bc,bd,cd⟩ := g
  constructor
  · intro j k
    unfold repair pair
    grind
  · intro j k
    unfold repair pair
    grind
  · intro j k l
    unfold repair pair
    grind

theorem hits_hub (i j k : α) (r : repair x a b c d i j k) :
    i = a ∨ i = b ∨ j = a ∨ j = b := by
  unfold repair pair at r
  grind

theorem legal {P : Paint α} (g : P a x ≠ P a b) (h : P b x ≠ P b a)
    (u : P a c ≠ P a d) (v : P b c ≠ P b d) (w : P c a ≠ P c b) (z : P d a ≠ P d b)
    (i j k : α) (r : repair x a b c d i j k) : P i j ≠ P i k := by
  unfold repair pair at r
  grind

end TriangleFree.Turn.Tip
