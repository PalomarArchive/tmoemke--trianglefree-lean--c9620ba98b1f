-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceMain

/-!
# An explicit language for the integer controller

The program has no arbitrary function gate. Branching, bounded array
construction and composition are part of the syntax. Loop bounds and
literal scales depend only on the dimension. The two external interfaces
are the integer maximizer and a single linear sign comparison.
-/
@[expose] public section
namespace StrongFace

abbrev Ix (m : ℕ) := Fin m
abbrev Mask (m : ℕ) := Finset (Fin m)

inductive Code (m : ℕ) : Type → Type → Type 1 where
  | copy {A} : Code m A A
  | left {A B} : Code m (A × B) A
  | right {A B} : Code m (A × B) B
  | both {A B C} : Code m A B → Code m A C → Code m A (B × C)
  | seq {A B C} : Code m A B → Code m B C → Code m A C
  | branch {A B} : Code m A Bool → Code m A B → Code m A B → Code m A B
  | byOpt {A B C} : Code m A (Option B) → Code m A C → Code m (A × B) C → Code m A C
  | putSome {A} : Code m A (Option A)
  | putNone {A B} : Code m A (Option B)
  | tab {A B} : Code m (A × Fin m) B → Code m A (Fin m → B)
  | get {B} : Code m ((Fin m → B) × Fin m) B
  | index {A} (i : Fin m) : Code m A (Fin m)
  | eqIx : Code m (Fin m × Fin m) Bool
  | bit {A} (b : Bool) : Code m A Bool
  | conj : Code m (Bool × Bool) Bool
  | inv : Code m Bool Bool
  | nilMask {A} : Code m A (Mask m)
  | allMask {A} : Code m A (Mask m)
  | member : Code m (Fin m × Mask m) Bool
  | mark : Code m (Fin m × Mask m) (Mask m)
  | z0 {A} : Code m A ℤ
  | z1 {A} : Code m A ℤ
  | add : Code m (ℤ × ℤ) ℤ
  | sub : Code m (ℤ × ℤ) ℤ
  | mul : Code m (ℤ × ℤ) ℤ
  | quot : Code m (ℤ × ℤ) ℤ
  | sgn : Code m ℤ ℤ
  | neg : Code m ℤ ℤ
  | lt : Code m (ℤ × ℤ) Bool
  | L {A} : Code m A ℤ
  | radix {A} : Code m A ℤ
  | probeAt : Code m (Mask m) ℤ
  | sumOn : Code m (Mask m × Z m) ℤ
  | dot : Code m (Z m × Z m) ℤ
  | asMat : Code m (Fin m → Z m) (Mat m)
  | rows : Code m (Mat m) (Fin m → Z m)
  | eye {A} : Code m A (Mat m)
  | initCof {A} : Code m A (Cofactors m)
  | fromCof : Code m (Cofactors m) (ℤ × (Fin m → Z m))
  | toCof : Code m (ℤ × (Fin m → Z m)) (Cofactors m)
  | ask : Code m (Z m) (Z m)
  | sign : Code m (Z m) Bool

namespace Code
variable {m : ℕ} {A B C : Type}

def eval (O : Z m → Z m) (g : Z m → Bool) : {A B : Type} → Code m A B → A → B
  | _, _, .copy, x => x
  | _, _, .left, x => x.1
  | _, _, .right, x => x.2
  | _, _, .both a b, x => (eval O g a x, eval O g b x)
  | _, _, .seq a b, x => eval O g b (eval O g a x)
  | _, _, .branch t a b, x => if eval O g t x then eval O g a x else eval O g b x
  | _, _, .byOpt t a b, x => match eval O g t x with
    | none => eval O g a x
    | some y => eval O g b (x,y)
  | _, _, .putSome, x => some x
  | _, _, .putNone, _ => none
  | _, _, .tab a, x => fun i => eval O g a (x,i)
  | _, _, .get, x => x.1 x.2
  | _, _, .index i, _ => i
  | _, _, .eqIx, x => decide (x.1 = x.2)
  | _, _, .bit b, _ => b
  | _, _, .conj, x => x.1 && x.2
  | _, _, .inv, x => !x
  | _, _, .nilMask, _ => ∅
  | _, _, .allMask, _ => Finset.univ
  | _, _, .member, x => decide (x.1 ∈ x.2)
  | _, _, .mark, x => insert x.1 x.2
  | _, _, .z0, _ => 0
  | _, _, .z1, _ => 1
  | _, _, .add, x => x.1 + x.2
  | _, _, .sub, x => x.1 - x.2
  | _, _, .mul, x => x.1 * x.2
  | _, _, .quot, x => x.1 / x.2
  | _, _, .sgn, x => x.sign
  | _, _, .neg, x => -x
  | _, _, .lt, x => decide (x.1 < x.2)
  | _, _, .L, _ => scale m
  | _, _, .radix, _ => (m:ℤ)*budget m + 1
  | _, _, .probeAt, x => probe m x.card
  | _, _, .sumOn, x => ∑ i ∈ x.1, x.2 i
  | _, _, .dot, x => x.1 ⬝ᵥ x.2
  | _, _, .asMat, x => Matrix.of x
  | _, _, .rows, x => fun i => x i
  | _, _, .eye, _ => 1
  | _, _, .initCof, _ => Cofactors.initial m
  | _, _, .fromCof, x => (x.D,x.v)
  | _, _, .toCof, x => ⟨x.1,x.2⟩
  | _, _, .ask, x => O x
  | _, _, .sign, x => g x

/-- Count all syntax nodes, with a copy for every array element and
both arms of each conditional. This is a static upper bound. An array
primitive or a call counts once. -/
def size : {A B : Type} → Code m A B → ℕ
  | _, _, .both a b => size a + size b + 1
  | _, _, .seq a b => size a + size b + 1
  | _, _, .branch t a b => size t + size a + size b + 1
  | _, _, .byOpt t a b => size t + size a + size b + 1
  | _, _, .tab a => m * (size a + 1) + 1
  | _, _, _ => 1

end Code
end StrongFace
