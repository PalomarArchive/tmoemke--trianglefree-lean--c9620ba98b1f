-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyRoundBase
public import TriangleFree.ShiftInitial
public import TriangleFree.Valuation

@[expose] public section

namespace TriangleFree.Forest.Tag
open Finset Graph
variable {n m l : ℕ} {β : Type} {G : Graph n m} {ι : Type}

def load (f : Fin l → Fin n) (X : Word l) : Vec n :=
  fun v => ∑ a, slot (f a) v * bit (X a)

structure Encoding (O : Occupancy n β) (l : ℕ) where
  loc : Fin l → Fin n
  S : Finset (Word l)
  F : Word l → ℚ
  exchange : Exchange S F
  even : ∀ X ∈ S, EvenStep (load loc X)
  read : ∀ b, ∃ X ∈ S, O.load b = load loc X ∧ O.score b ≤ F X
  write : ∀ X ∈ S, ∃ b, O.load b = load loc X ∧ F X ≤ O.score b

def Balanced (z : Vec n) (q : ℕ) : Prop :=
  ∃ t : ℤ, (∑ v, z v) + (q : ℚ) = 2 * (t : ℚ)

structure Columns [Fintype ι] (r s : Vec n) (X Y : Word l) (d : ι → Vec n)
    (tag : ι → Finset (Fin l)) : Prop where
  cover : ∀ a, (∃ i, a ∈ tag i) ↔ X a ≠ Y a
  sep : ∀ i j a, a ∈ tag i → a ∈ tag j → i = j
  total : ∑ i, d i = s - r
  short : ∀ i, Short (d i) (tag i).card
  even : Pairable r → Pairable s → ∀ i, Balanced (d i) (tag i).card
  left : ∀ v, r v = 2 → ∀ i, d i v ≤ 0
  right : ∀ v, s v = 2 → ∀ i, 0 ≤ d i v

def Changed (tag : ι → Finset (Fin l)) (X Y A C : Word l) (D E : Finset ι) : Prop :=
  (∀ a, X a = Y a → A a = X a ∧ C a = Y a) ∧
  ∀ i, ∀ a ∈ tag i, (A a ≠ X a ↔ i ∈ D) ∧ (C a ≠ Y a ↔ i ∈ E)

def MatchAt (r s : Vec n) (d : ι → Vec n) (D E : Finset ι) : Prop :=
  ∀ v, r v = 2 ∨ s v = 2 → ∀ i, d i v ≠ 0 → (i ∈ D ↔ i ∈ E)

def Decode (P : Model G β) (r s : Vec n) (x y : Word m × β)
    (S : Finset (Word l)) (F : Word l → ℚ) (X Y : Word l)
    (d : ι → Vec n) (tag : ι → Finset (Fin l)) (c : ι → ℚ) : Prop :=
  ∀ (D E : Finset ι) (A C : Word l), A ∈ S → C ∈ S → Changed tag X Y A C D E →
    F X + F Y ≤ F A + F C - (∑ i ∈ D, c i) + (∑ i ∈ E, c i) →
    MatchAt r s d D E → (∑ i ∈ D, d i) = ∑ i ∈ E, d i →
    P.Output x y r s (r + ∑ i ∈ D, d i) (s - ∑ i ∈ E, d i)

end TriangleFree.Forest.Tag
