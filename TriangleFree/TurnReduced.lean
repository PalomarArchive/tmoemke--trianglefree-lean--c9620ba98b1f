-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnInstalled
public import TriangleFree.TurnCombineBase

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring BookPath Panel Panel.Routing
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {x y z : Transcript n A.edges}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (terminal B).State} (F : Assembly.Copy A B rep D Z L Y)
    (R : A.graph.TurnRule M)
variable (b : Books D A.edges)

/-- All tested gates are outside the terminal image. The two star
sums on the right involve only the original edges removed by books.
An internal wire has both of its ends outside the image. -/
structure Reduced : Prop where
  internal : ∀ q : D.Pin, q.1 ∉ Set.range F.gate → D.outlet q = none →
    ∀ z, A.graph.Admissible M z → ∀ x y,
    A.graph.Completed M (L.B (b.read q)) (L.C (b.read q)) x z →
    A.graph.Completed M (L.B (b.read (D.mate q))) (L.C (b.read (D.mate q))) y z →
    b.gateSignal y (D.mate q) = -b.gateSignal x q
  external : ∀ q : D.Pin, q.1 ∉ Set.range F.gate → ∀ v, D.outlet q = some v →
    ∀ z, A.graph.Admissible M z → ∀ x y,
    A.graph.Completed M (L.B (b.read q)) (L.C (b.read q)) x z →
    A.graph.Completed M ∅ {v} y z → b.starSignal y q = -b.gateSignal x q
  reverse : ∀ z, A.graph.Admissible M z → ∀ i j, i ∉ Set.range F.gate → j ∉ Set.range F.gate →
    ∀ x y, A.graph.Completed M (L.B i) (L.C i) x z → A.graph.Completed M (L.B j) (L.C j) y z →
      b.move i j x = -b.move j i y
  stars : F.ReducedStars R b.starSignal
  gate : ∀ i, i ∉ Set.range F.gate → GateOK (A := A) D L M Z (F.install R b) i

theorem internal_out (q : D.Pin) (h : D.outlet q = none) : q.1 ∉ Set.range F.gate := by
  intro inside
  obtain ⟨p,rfl⟩ := (F.pin_range q).mpr inside
  rw [F.pin_loc] at h
  contradiction

theorem mate_out (q : D.Pin) (h : D.outlet q = none) : (D.mate q).1 ∉ Set.range F.gate := by
  by_cases eq : D.mate q = q
  · rw [eq]
    exact F.internal_out q h
  intro inside
  obtain ⟨p,hp⟩ := (F.pin_range _).mpr inside
  have act := F.pin_loc p
  rw [hp] at act
  have fix : D.mate (D.mate q) = D.mate q := D.free _ _ _ act
  exact eq (fix.symm.trans (D.inv q))

end TriangleFree.Forest.Stage.Assembly.Copy
