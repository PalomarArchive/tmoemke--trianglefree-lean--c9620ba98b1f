-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EntrySmall
public import TriangleFree.Run
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace TriangleFree

/-- A rational maximization problem in unrestricted variables. Every
constraint is a weak upper bound. The columns and rows have explicit
finite ordinal indices, including for feasibility tests. -/
structure Lp (p r : ℕ) where
  row : Fin r → Vec p
  rhs : Vec r
  obj : Vec p

namespace Lp
variable {p r s m d : ℕ}

def Holds (A : Lp p r) (Y : Vec p) : Prop :=
  ∀ i, dot (A.row i) Y ≤ A.rhs i

def Feasible (A : Lp p r) : Prop := ∃ Y, A.Holds Y

/-- The optimization oracle reports infeasibility or an attained finite
maximum. In particular no reply is valid for an unbounded problem. -/
def Answers (A : Lp p r) : Option ℚ → Prop
  | none => ¬ A.Feasible
  | some v => (∀ Y, A.Holds Y → dot A.obj Y ≤ v) ∧ ∃ Y, A.Holds Y ∧ dot A.obj Y = v

abbrev Rows (p r : ℕ) := Fin r → Vec p × ℚ

def ofRows (R : Rows p r) (w : Vec p) : Lp p r where
  row := fun i => (R i).1
  rhs := fun i => (R i).2
  obj := w

def Satisfies (R : Rows p r) (Y : Vec p) : Prop :=
  ∀ i, dot (R i).1 Y ≤ (R i).2

theorem ofRows_holds (R : Rows p r) (w Y : Vec p) :
    (ofRows R w).Holds Y ↔ Satisfies R Y := Iff.rfl

theorem forall_append {α : Type} (P : α → Prop) (A : Fin r → α) (B : Fin s → α) :
    (∀ i, P (Fin.append A B i)) ↔ (∀ i, P (A i)) ∧ ∀ j, P (B j) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd s i),
      fun j => by simpa only [Fin.append_right] using h (Fin.natAdd r j)⟩
  rintro ⟨h,k⟩ i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact h j
  intro j
  rw [Fin.append_right]
  exact k j

theorem satisfies_append (A : Rows p r) (B : Rows p s) (Y : Vec p) :
    Satisfies (Fin.append A B) Y ↔ Satisfies A Y ∧ Satisfies B Y :=
  forall_append (fun q : Vec p × ℚ => dot q.1 Y ≤ q.2) A B

theorem dot_append (w y : Vec m) (a z : Vec d) :
    dot (Fin.append w a) (Fin.append y z) = dot w y + dot a z := by
  simp only [dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem split (Y : Vec (m+d)) : ∃ y z, Y = Fin.append (m := m) (n := d) y z := by
  refine ⟨fun i => Y (Fin.castAdd d i), fun j => Y (Fin.natAdd m j), ?_⟩
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
  intro j
  rw [Fin.append_right]

def equality (a : Vec p) (b : ℚ) : Rows p 2 :=
  Fin.append (fun _ : Fin 1 => (a,b)) (fun _ : Fin 1 => (-a,-b))

theorem satisfies_equality (a : Vec p) (b : ℚ) (Y : Vec p) :
    Satisfies (equality a b) Y ↔ dot a Y = b := by
  rw [equality,satisfies_append]
  simp [Satisfies,le_antisymm_iff]

/-- Fixed padding for coordinate equalities, one row of each sign per
coordinate. This also handles a zero-dimensional projection. -/
def zeros (a : Fin r → Vec p) : Rows p (2*r) :=
  Fin.append (fun i => (a i, (0 : ℚ))) (fun i => (-a i, (0 : ℚ))) ∘ Fin.cast (two_mul r)

theorem forall_cast {α : Type} (P : α → Prop) (A : Fin s → α) (h : r = s) :
    (∀ i, P ((A ∘ Fin.cast h) i)) ↔ ∀ i, P (A i) := by
  subst s
  exact Iff.rfl

theorem satisfies_zeros (a : Fin r → Vec p) (Y : Vec p) :
    Satisfies (zeros a) Y ↔ ∀ i, dot (a i) Y = 0 := by
  rw [zeros]
  refine (forall_cast (fun q : Vec p × ℚ => dot q.1 Y ≤ q.2) _ _).trans ?_
  refine (forall_append (fun q : Vec p × ℚ => dot q.1 Y ≤ q.2) _ _).trans ?_
  simp only [Query.dot_neg,neg_nonpos,le_antisymm_iff,forall_and]

end Lp

end TriangleFree
