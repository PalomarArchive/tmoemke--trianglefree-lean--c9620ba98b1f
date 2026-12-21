-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Query
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! A finite homogeneous matrix for a bounded family of star queries.
The mass of the empty transcript is the homogenizing variable. No column
is indexed by an assignment to an unbounded set of vertices. -/
namespace TriangleFree.Query
open Finset

abbrev Cell (V A : Type) (k : ℕ) := {s : Finset (V × A) // s.card ≤ k}
abbrev Row (V A : Type) (k m : ℕ) :=
  Cell V A k ⊕ (Cell V A k ⊕ (Cell V A k × V × Bool ⊕ Fin m × Bool))

variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
  {k m : ℕ}

abbrev dim (V A : Type) [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
    (k : ℕ) := Fintype.card (Cell V A k)
abbrev count (V A : Type) [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
    (k m : ℕ) := Fintype.card (Row V A k m)

structure Spec (V A : Type) (m : ℕ) where
  read : Fin m → V
  pick : Fin m → A → Bool
  allow : Finset (V × A) → Prop

def Coherent (s : Finset (V × A)) : Prop :=
  ∀ v a b, (v,a) ∈ s → (v,b) ∈ s → a = b

def Spec.legal (D : Spec V A m) (s : Finset (V × A)) := Coherent s ∧ D.allow s

noncomputable section

def index (k : ℕ) (s : Finset (V × A)) : Fin (dim V A k) :=
  Fintype.equivFin (Cell V A k) (if h : s.card ≤ k then ⟨s,h⟩ else ⟨∅,by simp⟩)

def δ {d : ℕ} (i : Fin d) : Vec d := fun j => if i = j then 1 else 0

def dir (b : Bool) : ℚ := if b then -1 else 1

def marginal (k : ℕ) (s : Finset (V × A)) (v : V) : Vec (dim V A k) :=
  (∑ a : A, δ (index k (insert (v,a) s))) - δ (index k s)

def output (D : Spec V A m) (M : Word m) (k : ℕ) (i : Fin m) : Vec (dim V A k) :=
  ∑ a : A, (bit (D.pick i a) - bit (M i)) • δ (index k {(D.read i,a)})

def edge : Row V A k m → Vec m
  | .inr (.inr (.inr (i,b))) => dir b • δ i
  | _ => 0

def aux (D : Spec V A m) (M : Word m) (k : ℕ) : Row V A k m → Vec (dim V A k) := by
  classical
  exact fun
  | .inl s => -δ (index k s.val)
  | .inr (.inl s) => if D.legal s.val then 0 else δ (index k s.val)
  | .inr (.inr (.inl (s,v,b))) =>
    if s.val.card < k then dir b • marginal k s.val v else 0
  | .inr (.inr (.inr (i,b))) => -(dir b • output D M k i)

def Spec.matrix (D : Spec V A m) (M : Word m) (k : ℕ) :
    Lift m (dim V A k) (count V A k m) where
  edgeRow := edge ∘ (Fintype.equivFin (Row V A k m)).symm
  auxRow := aux D M k ∘ (Fintype.equivFin (Row V A k m)).symm

theorem row_iff (D : Spec V A m) (M : Word m) (k : ℕ) (y : Vec m) (z : Vec (dim V A k)) :
    (D.matrix M k).Holds y z ↔ ∀ r : Row V A k m, dot (edge r) y + dot (aux D M k r) z ≤ 0 := by
  constructor
  · intro h r
    simpa only [Spec.matrix, Function.comp_apply, Equiv.symm_apply_apply]
      using h ((Fintype.equivFin (Row V A k m)) r)
  · exact fun h i => h _

@[simp] theorem dot_δ {d : ℕ} (i : Fin d) (y : Vec d) : dot (δ i) y = y i := by
  simp [δ,dot]

@[simp] theorem dot_zero {d : ℕ} (y : Vec d) : dot 0 y = 0 := by simp [dot]
@[simp] theorem dot_neg {d : ℕ} (x y : Vec d) : dot (-x) y = -dot x y := by simp [dot]
@[simp] theorem dot_scale {d : ℕ} (c : ℚ) (x y : Vec d) :
    dot (c • x) y = c * dot x y := by simp [dot, mul_assoc, mul_sum]

omit [DecidableEq A] in
theorem dot_sum {d : ℕ} (x : A → Vec d) (y : Vec d) :
    dot (∑ a, x a) y = ∑ a, dot (x a) y := by
  simp only [dot, Finset.sum_apply, sum_mul]
  rw [sum_comm]

@[simp] theorem dot_marginal (s : Finset (V × A)) (v : V) (z : Vec (dim V A k)) :
    dot (marginal k s v) z = (∑ a, z (index k (insert (v,a) s))) - z (index k s) := by
  have sub (x y : Vec (dim V A k)) : dot (x-y) z = dot x z - dot y z := by
    simp [dot, sub_mul, sum_sub_distrib]
  rw [marginal,sub,dot_sum]
  simp

def gain (D : Spec V A m) (M : Word m) (p : Finset (V × A) → ℚ) : Vec m :=
  fun i => ∑ a : A, (bit (D.pick i a) - bit (M i)) * p {(D.read i,a)}

@[simp] theorem dot_output (D : Spec V A m) (M : Word m) (i : Fin m) (z : Vec (dim V A k)) :
    dot (output D M k i) z = gain D M (z ∘ index k) i := by
  simp [output, dot_sum, gain]

end
end TriangleFree.Query
