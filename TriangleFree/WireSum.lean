-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePanel

@[expose] public section

/-! Side-by-side panels have disjoint pin sets. Two pins can be open at
the same physical vertex even when they belong to different panels. -/
namespace TriangleFree.Wiring.Panel
open Finset
open scoped Classical
variable {n : ℕ} (P Q : Panel n)

def joinCell : P.I ⊕ Q.I → Cell
  | .inl i => P.cell i
  | .inr i => Q.cell i

abbrev JoinPin := Σ i, Fin (P.joinCell Q i).width

def leftPin (p : P.Pin) : P.JoinPin Q := ⟨.inl p.1,p.2⟩
def rightPin (p : Q.Pin) : P.JoinPin Q := ⟨.inr p.1,p.2⟩

def joinMate : P.JoinPin Q → P.JoinPin Q
  | ⟨.inl i,j⟩ => P.leftPin Q (P.mate ⟨i,j⟩)
  | ⟨.inr i,j⟩ => P.rightPin Q (Q.mate ⟨i,j⟩)

theorem joinMate_left (p : P.Pin) :
    P.joinMate Q (P.leftPin Q p) = P.leftPin Q (P.mate p) := rfl

theorem joinMate_right (p : Q.Pin) :
    P.joinMate Q (P.rightPin Q p) = P.rightPin Q (Q.mate p) := rfl

def joinLoc : ∀ i, Fin (P.joinCell Q i).width → Option (Fin n)
  | .inl i => P.loc i
  | .inr i => Q.loc i

def join : Panel n where
  I := P.I ⊕ Q.I
  cell := P.joinCell Q
  mate := P.joinMate Q
  inv := by
    rintro ⟨i,j⟩
    cases i with
    | inl i =>
      change P.joinMate Q (P.leftPin Q (P.mate ⟨i,j⟩)) = _
      rw [joinMate_left,P.inv]
      rfl
    | inr i =>
      change P.joinMate Q (P.rightPin Q (Q.mate ⟨i,j⟩)) = _
      rw [joinMate_right,Q.inv]
      rfl
  loc := P.joinLoc Q
  free := by
    intro i j v h
    cases i with
    | inl i => exact congrArg (P.leftPin Q) (P.free i j v h)
    | inr i => exact congrArg (P.rightPin Q) (Q.free i j v h)

def pair (X : P.State) (Y : Q.State) : (P.join Q).State
  | .inl i => X i
  | .inr i => Y i

theorem pair_valid (X : P.State) (Y : Q.State) :
    (P.join Q).Valid (P.pair Q X Y) ↔ P.Valid X ∧ Q.Valid Y := by
  constructor
  · rintro ⟨localOk,links⟩
    exact ⟨⟨fun i => localOk (.inl i),fun p => links (P.leftPin Q p)⟩,
      ⟨fun i => localOk (.inr i),fun p => links (P.rightPin Q p)⟩⟩
  rintro ⟨hx,hy⟩
  constructor
  · rintro (i|i)
    · exact hx.1 i
    · exact hy.1 i
  rintro ⟨i|i,j⟩
  · exact hx.2 ⟨i,j⟩
  · exact hy.2 ⟨i,j⟩

theorem pair_score (X : P.State) (Y : Q.State) :
    (P.join Q).score (P.pair Q X Y) = P.score X + Q.score Y := by
  unfold score
  exact Fintype.sum_sum_type _

theorem pair_load (X : P.State) (Y : Q.State) (v : Fin n) :
    (P.join Q).load (P.pair Q X Y) v = P.load X v + Q.load Y v := by
  unfold load
  exact Fintype.sum_sum_type _

theorem unpair (Z : (P.join Q).State) : ∃ X Y, P.pair Q X Y = Z := by
  refine ⟨fun i => Z (.inl i),fun i => Z (.inr i),?_⟩
  funext i
  cases i <;> rfl

def empty (n : ℕ) : Panel n where
  I := Empty
  cell := Empty.elim
  mate := id
  inv := fun _ => rfl
  loc := fun i => Empty.elim i
  free := fun _ _ _ _ => rfl

theorem empty_valid (n : ℕ) : ∃ X : (Panel.empty n).State, (Panel.empty n).Valid X :=
  ⟨fun i => Empty.elim i,fun i => Empty.elim i,fun _ => rfl⟩

theorem empty_load (n : ℕ) (X : (Panel.empty n).State) (v : Fin n) :
    (Panel.empty n).load X v = 0 := by
  apply sum_eq_zero
  intro i _
  exact Empty.elim i

theorem empty_score (n : ℕ) (X : (Panel.empty n).State) :
    (Panel.empty n).score X = 0 := by
  apply sum_eq_zero
  intro i _
  exact Empty.elim i

end TriangleFree.Wiring.Panel
