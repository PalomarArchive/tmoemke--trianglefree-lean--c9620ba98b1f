-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireBook

@[expose] public section

namespace TriangleFree.Wiring.BookPanel
open Finset
open scoped Classical
variable {n m : ℕ} (D : BookPanel n m)

def atPin (X : D.net.State) (p : D.Pin) : Bool := X p.1 p.2

def coupled (X : D.net.State) (i : ↥D.T) (e : ↥D.E) : Prop :=
  X (.inl e) (Fin.castAdd n i.val) = X (.inr i) (Fin.castAdd 2 e.val)

theorem valid_iff (X : D.net.State) :
    D.net.Valid X ↔ (∀ e : ↥D.E, X (.inl e) ∈ D.S e) ∧
      (∀ i : ↥D.T, X (.inr i) ∈ evenWords D.allowed) ∧ ∀ i e, D.coupled X i e := by
  constructor
  · intro h
    refine ⟨fun e => h.1 (.inl e),fun i => h.1 (.inr i),?_⟩
    intro i e
    have eq : D.atPin X (D.book e (Fin.castAdd n i.val)) =
        D.atPin X (D.mate (D.book e (Fin.castAdd n i.val))) :=
      h.2 (D.book e (Fin.castAdd n i.val))
    rw [mate_left,dite_eq_left i.property] at eq
    exact eq
  rintro ⟨books,hubs,wires⟩
  refine ⟨?_,?_⟩
  · intro x
    change ↥D.E ⊕ ↥D.T at x
    cases x with
    | inl e => exact books e
    | inr i => exact hubs i
  change ∀ p : D.Pin, D.atPin X p = D.atPin X (D.mate p)
  rintro ⟨e|i,j⟩
  · change D.atPin X (D.book e j) = D.atPin X (D.mate (D.book e j))
    refine Fin.addCases ?_ ?_ (j : Fin (n+n))
    · intro i
      rw [mate_left]
      split
      · exact wires ⟨i,by assumption⟩ e
      rfl
    · intro i
      rw [mate_right]
  · change D.atPin X (D.hub i j) = D.atPin X (D.mate (D.hub i j))
    refine Fin.addCases ?_ ?_ (j : Fin (m+2))
    · intro e
      rw [mate_in]
      split
      · exact (wires i ⟨e,by assumption⟩).symm
      rfl
    · intro b
      rw [mate_out]

end TriangleFree.Wiring.BookPanel
