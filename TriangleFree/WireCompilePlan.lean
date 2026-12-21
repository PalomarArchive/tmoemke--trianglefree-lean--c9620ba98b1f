-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompile

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}

/-- Native chart data. There are no padding pins and no translation of
gate names in these fields. -/
structure Charts (P : Panel k) (G : Graph n m) (M : Word m) (w : Vec m) where
  B : P.I → Finset (Fin n)
  C : P.I → Finset (Fin n)
  bd : ∀ i, 77 * (B i).card + 25 * (C i).card ≤ 154
  see : P.I → P.Pin → Prop
  signal : P.I → Transcript n m → P.Pin → ℚ
  reader : P.Pin → P.I
  part : ∀ i, Fin (P.cell i).width → Fin (P.cell i).width → Transcript n m → ℚ
  coeff : P.I → Vec m
  total : ∀ e, ∑ i, coeff i e = w e
  cover : ∀ i e, coeff i e ≠ 0 → (G.edge e).1 ∈ B i ∪ C i ∨ (G.edge e).2 ∈ B i ∪ C i
  credit : P.I → Transcript n m → ℚ
  transfer : P.I → P.I → Transcript n m → ℚ

namespace Charts
variable (D : P.Charts G M w)

def Sees (i : P.I) (x z : Transcript n m) : Prop := G.Completed M (D.B i) (D.C i) x z

def Valid (i : P.I) (x : Transcript n m) : Prop :=
  ∃ z, G.Admissible M z ∧ D.Sees i x z

structure Consistent : Prop where
  agree : ∀ z, G.Admissible M z → ∀ p c, D.see c p → ∀ x y,
    D.Sees (D.reader p) x z → D.Sees c y z → D.signal (D.reader p) x p = D.signal c y p
  paired : ∀ z, G.Admissible M z → ∀ p x y,
    D.Sees (D.reader p) x z → D.Sees (D.reader (P.mate p)) y z →
      D.signal (D.reader (P.mate p)) y (P.mate p) = -D.signal (D.reader p) x p
  split : ∀ z, G.Admissible M z → ∀ v i x, D.Sees (D.reader ⟨v,i⟩) x z →
    D.signal (D.reader ⟨v,i⟩) x ⟨v,i⟩ = ∑ j, D.part v i j x
  cancel : ∀ z, G.Admissible M z → ∀ v i j x y,
    D.Sees (D.reader ⟨v,i⟩) x z → D.Sees (D.reader ⟨v,j⟩) y z →
      D.part v i j x = -D.part v j i y
  pay : ∀ i x, D.Valid i x →
    (∑ e, D.coeff i e * (bit (reported x e) - bit (M e))) +
      ∑ j, D.transfer i j x ≤ D.credit i x
  reverse : ∀ z, G.Admissible M z → ∀ i j x y,
    D.Sees i x z → D.Sees j y z → D.transfer i j x = -D.transfer j i y

inductive Local (X : P.State) (v : P.I) : Prop
  | two (seen : ∀ i, D.see v ⟨v,i⟩) (ok : Fin (P.cell v).width → Prop)
      (dom : ∀ Y, Y ∈ (P.cell v).S ↔ TwoBits ok Y) (p : Vec (P.cell v).width)
      (score : ∀ Y, (P.cell v).F Y = value p Y) (Y : Transcript n m → Word (P.cell v).width)
      (valid : ∀ x, D.Valid v x → Y x ∈ (P.cell v).S)
      (balanced : ∀ x, D.Valid v x → ∑ i, D.signal v x ⟨v,i⟩ = 0)
      (size : ∀ x, D.Valid v x → ∀ i, |D.signal v x ⟨v,i⟩| = |diff (X v) (Y x) i|)
      (pays : ∀ x, D.Valid v x → D.credit v x ≤ (P.cell v).F (Y x) - (P.cell v).F (X v))
  | trails (seen : ∀ i, D.see v ⟨v,i⟩)
      (works : ∀ x, D.Valid v x → ∃ (j : ℕ) (I : Finset (Fin j)) (f h : Fin j → Fin (P.cell v).width),
        (∀ i, D.signal v x ⟨v,i⟩ = (Trails.net f h I {i} : ℚ)) ∧
        Trails.Pays f h I (P.cell v).S (X v) (P.cell v).F (D.credit v x))
  | affine (p : Vec (P.cell v).width) (b : ℚ)
      (changes : ∀ i j, i ≠ j → P.mate ⟨v,i⟩ ≠ ⟨v,i⟩ → P.mate ⟨v,j⟩ ≠ ⟨v,j⟩ →
        flip (X v) i j ∈ (P.cell v).S)
      (score : ∀ Y ∈ (P.cell v).S, (P.cell v).F Y = b + value p Y)
      (seen : ∀ i, p i ≠ 0 → D.see v ⟨v,i⟩)
      (pays : ∀ x, D.Valid v x →
        D.credit v x ≤ ∑ i, p i * sign (X v) i * |D.signal v x ⟨v,i⟩|)

end Charts
end TriangleFree.Wiring.Panel
