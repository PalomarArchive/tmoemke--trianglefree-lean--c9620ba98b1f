-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldBase

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy.Books
open Graph Finset Wiring BookPath Query
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {D : Panel n} {H : Graph n k}
    {w : Vec k}

structure Links (G : Graph n m) (M : Word m) (b : Books D m)
    (L : D.Layout H w) (keep : D.I → Prop) : Prop where
  internal : ∀ q : D.Pin, keep q.1 → D.outlet q = none →
    ∀ z, G.Admissible M z → ∀ x y,
    G.Completed M (L.B (b.read q)) (L.C (b.read q)) x z →
    G.Completed M (L.B (b.read (D.mate q))) (L.C (b.read (D.mate q))) y z →
    b.gateSignal y (D.mate q) = -b.gateSignal x q
  external : ∀ q : D.Pin, keep q.1 → ∀ v, D.outlet q = some v →
    ∀ z, G.Admissible M z → ∀ x y,
    G.Completed M (L.B (b.read q)) (L.C (b.read q)) x z →
    G.Completed M ∅ {v} y z → b.starSignal y q = -b.gateSignal x q

structure Part (R : G.TurnRule M) (b : Books D m) (L : D.Layout H w)
    (ι : Fin k → Fin m) (Z : D.State) (gone : Finset (Fin k)) (keep : D.I → Prop) : Prop where
  links : b.Links G M L keep
  reverse : ∀ z, G.Admissible M z → ∀ i j x y,
    G.Completed M (L.B i) (L.C i) x z → G.Completed M (L.B j) (L.C j) y z →
      b.move i j x = -b.move j i y
  idle : ∀ i j, ¬keep j → b.move i j = 0
  stars : b.Stars R Z ι gone keep
  gate : ∀ i, keep i → b.Gate G M L ι Z i

end TriangleFree.Forest.Stage.Assembly.Copy.Books
