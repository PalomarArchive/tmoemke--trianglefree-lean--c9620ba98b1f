-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePanel
public import TriangleFree.SlotParity
public import TriangleFree.SlotProject

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m : ℕ}

/-- A book sends a single bit to each hub and exposes the two slots
at every outside vertex. The nonincident hub bits are identically
zero on the book domain, so they can be wired in the same way. -/
structure BookPanel (n m : ℕ) where
  E : Finset (Fin m)
  T : Finset (Fin n)
  S : ↥E → Finset (Word (n+n))
  F : ↥E → Word (n+n) → ℚ
  ex : ∀ e, Exchange (S e) (F e)
  rate : Fin n → ℚ

namespace BookPanel
variable (D : BookPanel n m)

def allowed : Fin (m+2) → Prop := Fin.append (fun e => e ∈ D.E) (fun _ => True)

def prices (i : Fin n) : Vec (m+2) := Fin.append (fun _ => 0) (fun _ => D.rate i)

noncomputable def cell : ↥D.E ⊕ ↥D.T → Cell
  | .inl e => ⟨n+n,D.S e,D.F e,D.ex e⟩
  | .inr i => ⟨m+2,evenWords D.allowed,value (D.prices i.val),even_exchange _ _⟩

abbrev Pin := Σ i, Fin (D.cell i).width

def book (e : ↥D.E) (j : Fin (n+n)) : D.Pin := ⟨.inl e,j⟩
def hub (i : ↥D.T) (j : Fin (m+2)) : D.Pin := ⟨.inr i,j⟩

def mate : D.Pin → D.Pin
  | ⟨.inl e,j⟩ => Fin.append
      (fun i => if h : i ∈ D.T then D.hub ⟨i,h⟩ (Fin.castAdd 2 e.val)
        else D.book e (Fin.castAdd n i))
      (fun i => D.book e (Fin.natAdd n i)) (j : Fin (n+n))
  | ⟨.inr i,j⟩ => Fin.append
      (fun e => if h : e ∈ D.E then D.book ⟨e,h⟩ (Fin.castAdd n i.val)
        else D.hub i (Fin.castAdd 2 e))
      (fun b => D.hub i (Fin.natAdd m b)) (j : Fin (m+2))

def loc : ∀ i, Fin (D.cell i).width → Option (Fin n)
  | .inl _,j => Fin.append (fun i => if i ∈ D.T then none else some i)
      (fun i => if i ∈ D.T then none else some i) (j : Fin (n+n))
  | .inr i,j => Fin.append (fun _ => none) (fun _ => some i.val) (j : Fin (m+2))

theorem mate_left (e : ↥D.E) (i : Fin n) :
    D.mate (D.book e (Fin.castAdd n i)) =
      if h : i ∈ D.T then D.hub ⟨i,h⟩ (Fin.castAdd 2 e.val) else D.book e (Fin.castAdd n i) := by
  simp only [book,mate,Fin.append_left]

theorem mate_right (e : ↥D.E) (i : Fin n) :
    D.mate (D.book e (Fin.natAdd n i)) = D.book e (Fin.natAdd n i) := by
  simp only [book,mate,Fin.append_right]

theorem mate_in (i : ↥D.T) (e : Fin m) :
    D.mate (D.hub i (Fin.castAdd 2 e)) =
      if h : e ∈ D.E then D.book ⟨e,h⟩ (Fin.castAdd n i.val) else D.hub i (Fin.castAdd 2 e) := by
  simp only [hub,mate,Fin.append_left]

theorem mate_out (i : ↥D.T) (b : Fin 2) :
    D.mate (D.hub i (Fin.natAdd m b)) = D.hub i (Fin.natAdd m b) := by
  simp only [hub,mate,Fin.append_right]

theorem inv : Function.Involutive D.mate := by
  rintro ⟨e|i,j⟩
  · change D.mate (D.mate (D.book e j)) = D.book e j
    refine Fin.addCases ?_ ?_ (j : Fin (n+n))
    · intro i
      rw [mate_left]
      split
      · rw [mate_in,dite_eq_left e.property]
      · rw [mate_left,dite_eq_right (by assumption)]
    · intro i
      rw [mate_right,mate_right]
  · change D.mate (D.mate (D.hub i j)) = D.hub i j
    refine Fin.addCases ?_ ?_ (j : Fin (m+2))
    · intro e
      rw [mate_in]
      split
      · rw [mate_left,dite_eq_left i.property]
      · rw [mate_in,dite_eq_right (by assumption)]
    · intro b
      rw [mate_out,mate_out]

theorem free : ∀ i j v, D.loc i j = some v → D.mate ⟨i,j⟩ = ⟨i,j⟩ := by
  rintro (e|i) j
  · change ∀ v, D.loc (.inl e) j = some v → D.mate (D.book e j) = D.book e j
    refine Fin.addCases ?_ ?_ (j : Fin (n+n))
    · intro i v h
      rw [mate_left,dite_eq_right]
      intro hi
      simp [loc,hi] at h
    · exact fun i _ _ => D.mate_right e i
  · change ∀ v, D.loc (.inr i) j = some v → D.mate (D.hub i j) = D.hub i j
    refine Fin.addCases ?_ ?_ (j : Fin (m+2))
    · intro e v h
      simp [loc] at h
    · exact fun b _ _ => D.mate_out i b

noncomputable def net : Panel n :=
  ⟨↥D.E ⊕ ↥D.T,D.cell,D.mate,D.inv,D.loc,D.free⟩

end BookPanel
end TriangleFree.Wiring
