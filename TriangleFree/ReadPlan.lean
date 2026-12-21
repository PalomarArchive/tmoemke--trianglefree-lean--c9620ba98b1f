-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadObjective
public import TriangleFree.CompareOutcome

@[expose] public section

namespace TriangleFree.Graph
open Visible Query Query.Probe Finset
open scoped Classical
variable {n m k d : ℕ} (G : Graph n m) {M N : Word m}
    {U V : Finset (Fin n)} {s z : Record (Fin n) (Star m)}
open TriangleFree.Dual

/-- Admissibility uses only the contents of the record. There is no
assumption that a global labeled solution extends it. -/
structure Admissible (M : Word m) (z : Record (Fin n) (Star m)) : Prop where
  size : z.card ≤ 308
  coherent : Coherent z
  legal : G.starOK z
  feasible : G.Feasible (reported z)
  screens : G.Screen M z

abbrev Transcript (n m : ℕ) := Record (Fin n) (Star m)

/-- One family of gates, charts and rational functions, independent of
the law, its masses and even the size of the query budget. -/
structure ChartPlan (G : Graph n m) (M : Word m) (w : Vec m) (g r : ℕ) where
  inhabited : Nonempty (Fin g)
  W : Wires g r
  S : Domain g r
  F : Table g r ℚ
  A : Assignment g r
  exchange : ∀ v, Exchange (S v) (F v)
  feasible : Dual.Feasible W S A
  optimal : ∀ B, Dual.Feasible W S B → eval B F ≤ eval A F
  B : Fin g → Finset (Fin n)
  C : Fin g → Finset (Fin n)
  bd : ∀ i, 77 * (B i).card + 25 * (C i).card ≤ 154
  see : Fin g → Finset (Port g r)
  signal : Fin g → Transcript n m → Port g r → ℚ
  reader : Port g r → Fin g
  part : Fin g → Fin r → Fin r → Transcript n m → ℚ
  coeff : Fin g → Vec m
  total : ∀ e, ∑ i, coeff i e = w e
  cover : ∀ i e, coeff i e ≠ 0 → (G.edge e).1 ∈ B i ∪ C i ∨ (G.edge e).2 ∈ B i ∪ C i
  credit : Fin g → Transcript n m → ℚ
  transfer : Fin g → Fin g → Transcript n m → ℚ

namespace ChartPlan
variable {G} {g r : ℕ} {w : Vec m} (D : G.ChartPlan M w g r)

def Sees (i : Fin g) (x z : Transcript n m) : Prop := G.Completed M (D.B i) (D.C i) x z

def Valid (i : Fin g) (x : Transcript n m) : Prop :=
  ∃ z, G.Admissible M z ∧ D.Sees i x z

structure Consistent : Prop where
  agree : ∀ z, G.Admissible M z → ∀ p c, p ∈ D.see c → ∀ x y,
    D.Sees (D.reader p) x z → D.Sees c y z → D.signal (D.reader p) x p = D.signal c y p
  paired : ∀ z, G.Admissible M z → ∀ p x y,
    D.Sees (D.reader p) x z → D.Sees (D.reader (D.W.rev p)) y z →
      D.signal (D.reader (D.W.rev p)) y (D.W.rev p) = -D.signal (D.reader p) x p
  split : ∀ z, G.Admissible M z → ∀ v i x, D.Sees (D.reader (v,i)) x z →
    D.signal (D.reader (v,i)) x (v,i) = ∑ j, D.part v i j x
  cancel : ∀ z, G.Admissible M z → ∀ v i j x y,
    D.Sees (D.reader (v,i)) x z → D.Sees (D.reader (v,j)) y z →
      D.part v i j x = -D.part v j i y
  pay : ∀ i x, D.Valid i x →
    (∑ e, D.coeff i e * (bit (reported x e) - bit (M e))) +
      ∑ j, D.transfer i j x ≤ D.credit i x
  reverse : ∀ z, G.Admissible M z → ∀ i j x y,
    D.Sees i x z → D.Sees j y z → D.transfer i j x = -D.transfer j i y

/-- The gate tests only use single completed answers. In the trail
case the edge set and trail indices can depend on that answer. -/
inductive Local (v : Fin g) : Prop
  | two (seen : ∀ i, (v,i) ∈ D.see v) (ok : Fin r → Prop)
      (dom : ∀ X, X ∈ D.S v ↔ TwoBits ok X) (p : Vec r)
      (score : ∀ X, D.F v X = value p X) (Y : Transcript n m → Word r)
      (valid : ∀ x, D.Valid v x → Y x ∈ D.S v)
      (balanced : ∀ x, D.Valid v x → ∑ i, D.signal v x (v,i) = 0)
      (size : ∀ x, D.Valid v x → ∀ i, |D.signal v x (v,i)| = |diff (D.A v) (Y x) i|)
      (pays : ∀ x, D.Valid v x → D.credit v x ≤ D.F v (Y x) - D.F v (D.A v))
  | trails (seen : ∀ i, (v,i) ∈ D.see v)
      (works : ∀ x, D.Valid v x → ∃ (j : ℕ) (I : Finset (Fin j)) (f h : Fin j → Fin r),
        (∀ i, D.signal v x (v,i) = (Trails.net f h I {i} : ℚ)) ∧
        Trails.Pays f h I (D.S v) (D.A v) (D.F v) (D.credit v x))
  | affine (p : Vec r) (b : ℚ)
      (changes : ∀ i j, i ≠ j → D.W.rev (v,i) ≠ (v,i) → D.W.rev (v,j) ≠ (v,j) →
        flip (D.A v) i j ∈ D.S v)
      (score : ∀ X ∈ D.S v, D.F v X = b + value p X)
      (seen : ∀ i, p i ≠ 0 → (v,i) ∈ D.see v)
      (pays : ∀ x, D.Valid v x →
        D.credit v x ≤ ∑ i, p i * sign (D.A v) i * |D.signal v x (v,i)|)

end ChartPlan
end TriangleFree.Graph
