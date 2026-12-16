-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnOutcome
public import TriangleFree.MarkChain

@[expose] public section

/-! A book is checked on its original coordinates before it is joined to
the remaining panel. The exterior transcript is always on the original
graph. In particular no extension to a common feasible word is assumed. -/
namespace TriangleFree.Forest.Stage.Assembly.Copy.Books
open Graph Finset Wiring BookPath Query
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {D : Panel n} {H : Graph n k}
    {w : Vec k}

def Live (D : Panel n) (p : D.Pin) : Prop :=
  D.outlet p = none → D.mate p ≠ p

def Current (G : Graph n m) (M : Word m) (b : Books D m)
    (L : D.Layout H w) (i : D.I) : Prop :=
  ∃ A : Fin (D.cell i).width → Fin (D.cell i).width → Transcript n m → ℚ,
    (∀ z, G.Admissible M z → ∀ j x,
      G.Completed M (L.B (b.read ⟨i,j⟩)) (L.C (b.read ⟨i,j⟩)) x z →
      b.gateSignal x ⟨i,j⟩ = ∑ t, A j t x) ∧
    ∀ z, G.Admissible M z → ∀ j t x y,
      G.Completed M (L.B (b.read ⟨i,j⟩)) (L.C (b.read ⟨i,j⟩)) x z →
      G.Completed M (L.B (b.read ⟨i,t⟩)) (L.C (b.read ⟨i,t⟩)) y z →
        A j t x = -A t j y

noncomputable def fee (M : Word m) (b : Books D m) (L : D.Layout H w)
    (ι : Fin k → Fin m) (i : D.I) (x : Transcript n m) : ℚ :=
  (∑ e, L.coeff i e * (bit (reported x (ι e)) - bit (M (ι e)))) + ∑ j, b.move i j x

inductive Gate (G : Graph n m) (M : Word m) (b : Books D m)
    (L : D.Layout H w) (ι : Fin k → Fin m) (Z : D.State) (i : D.I) : Prop
  | tree (reads : ∀ j, b.read ⟨i,j⟩ = i)
      (works : ∀ x z, G.Completed M (L.B i) (L.C i) x z → G.Admissible M z →
        Receipt (D.cell i) (Z i) (fun j => b.gateSignal x ⟨i,j⟩) (b.fee M L ι i x))
  | affine (p : Vec (D.cell i).width) (a : ℚ)
      (changes : ∀ j t, j ≠ t → Live D ⟨i,j⟩ → Live D ⟨i,t⟩ → flip (Z i) j t ∈ (D.cell i).S)
      (score : ∀ Y ∈ (D.cell i).S, (D.cell i).F Y = a + value p Y)
      (seen : ∀ j, p j ≠ 0 → b.read ⟨i,j⟩ = i)
      (pays : ∀ x z, G.Completed M (L.B i) (L.C i) x z → G.Admissible M z →
        b.fee M L ι i x ≤ ∑ j, p j * sign (Z i) j * |b.gateSignal x ⟨i,j⟩|)
      (flow : b.Current G M L i)

structure Stars (R : G.TurnRule M) (Z : D.State) (b : Books D m)
    (ι : Fin k → Fin m) (gone : Finset (Fin k)) (keep : D.I → Prop) : Prop where
  unit : ∀ {v : Fin n} {x z}, G.Completed M ∅ {v} x z → G.Admissible M z →
    ∀ q : D.Pin, D.outlet q = some v → keep q.1 →
      b.starSignal x q ≠ 0 → |b.starSignal x q| = 1
  total : ∀ {v : Fin n} {x z}, G.Completed M ∅ {v} x z → G.Admissible M z →
    (∑ q ∈ univ.filter (fun q : D.Pin => D.outlet q = some v ∧ keep q.1),
      b.starSignal x q) =
      ∑ i ∈ gone, (R.signs x v false (Fin.castAdd 2 (ι i)) : ℚ)
  changes : ∀ {v : Fin n} {x z}, G.Completed M ∅ {v} x z → G.Admissible M z →
    (∑ q ∈ univ.filter (fun q : D.Pin => D.outlet q = some v ∧ keep q.1),
      (if D.pinBit Z q then -1 else 1) * |b.starSignal x q|) =
      ∑ i ∈ gone, diff (G.slots (G.double M) false v)
        (starSlots (answer x v) false) (Fin.castAdd 2 (ι i))

end TriangleFree.Forest.Stage.Assembly.Copy.Books
