-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CycleOdd
public import TriangleFree.Initial

@[expose] public section

/-!
Each active center is identified by its nonempty set of marks.
Ordinary wires form an involution which fixes the marks. A second
copy of a mark is its occurrence at the center. All unused copies
are fixed points. This keeps the type of ports unchanged at every step.
-/
namespace TriangleFree.Search

structure Layout (P : Type*) where
  wire : P → P
  inv : Function.Involutive wire
  groups : Finset (Finset P)
  apart : ∀ g ∈ groups, ∀ h ∈ groups, g ≠ h → Disjoint g h
  present : ∀ g ∈ groups, g.Nonempty
  fixed : ∀ g ∈ groups, ∀ p ∈ g, wire p = p

namespace Layout
open scoped Classical
noncomputable section
variable {P : Type*} (L : Layout P)

def marked (p : P) := ∃ g ∈ L.groups, p ∈ g

def mate : P ⊕ P → P ⊕ P
  | .inl p => if L.marked p then .inr p else .inl (L.wire p)
  | .inr p => if L.marked p then .inl p else .inr p

theorem marked_fixed {p} (h : L.marked p) : L.wire p = p := by
  obtain ⟨g,hg,hp⟩ := h
  exact L.fixed g hg p hp

theorem mate_inv : Function.Involutive L.mate := by
  rintro (p | p) <;> by_cases h : L.marked p
  · simp [mate,h]
  · have no : ¬ L.marked (L.wire p) := fun e => h ((L.inv p).symm.trans (L.marked_fixed e) ▸ e)
    simp [mate,h,no,L.inv p]
  · simp [mate,h]
  · simp [mate,h]

def Balanced (x : P → ℤ) := (∀ p, x p = x (L.wire p)) ∧ ∀ g ∈ L.groups, ∑ p ∈ g, x p = 0

def Centered (x : P → ℤ) := (∀ g ∈ L.groups, ∑ p ∈ g, x p = 0) ∧
  ∀ p, ¬L.marked p → x p = 0

structure Round (k : ℕ) where
  C : CycleOdd.Trace L.mate k
  visit : Fin k → Option (Finset P)
  real : ∀ i, visit i = none → ∃ p q, C.left i = .inl p ∧ C.right i = .inl q
  center : ∀ i g, visit i = some g → g ∈ L.groups ∧
    ∃ p ∈ g, ∃ q ∈ g, C.left i = .inr p ∧ C.right i = .inr q
  once : ∀ i j g, visit i = some g → visit j = some g → i = j

end
end Layout
end TriangleFree.Search
