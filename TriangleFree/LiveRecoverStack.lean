-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverLayer

@[expose] public section

/-!
Recover through the history, newest first. The top layer of a positive
price path is reversible by exchange. For lower layers the hypothesis
is a single-gate statement about the terminal maximizing family before
the corresponding contraction. With a blank initial layout this gives
an original feasible assignment and equality in the dual bound.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Position W D K} {U : Assignment n m}
    {T : X.L.Round k} {r : Port n m}

/-- The steps are those of a stack, equipped with the single-site law
at the common terminal score of Z. Only the steps in the chosen
history need carry the law. -/
inductive ReversibleStack (X Z : Position W D K) : Position W D K → ℕ → Prop
  | start : ReversibleStack X Z X 0
  | move {i : ℕ} {p : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}
      {Y : Position W D K} (prev : ReversibleStack X Z Y i)
      (act : Active Y.L Y.S Y.G p A c) : ReversibleStack X Z (Y.refresh act) i
  | push {i k : ℕ} {Y V : Position W D K} {T : Y.L.Round k} {r : Port n m}
      (prev : ReversibleStack X Z Y i) (step : Y.Step T V r) (rev : Y.Reversible T V Z) :
      ReversibleStack X Z V (i+1)

namespace ReversibleStack

theorem stack (h : X.ReversibleStack Z Y i) : X.Stack Y i := by
  induction h with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ step _ ih => exact .push ih step

/-- Only the layers below a positive outermost layer require extra
information. -/
theorem newest {q A c} (act : Active Y.L Y.S Y.G q A c)
    (prev : P.ReversibleStack (Y.refresh act) X i)
    (step : X.Step T Y r) (path : Y.LayerPath q) (pos : (Y.refresh act).Positive) :
    P.ReversibleStack (Y.refresh act) (Y.refresh act) (i+1) :=
  .move (.push prev step (step.reversible act path pos)) act

theorem recover (h : X.ReversibleStack Z Y i)
    (above : Y.Stack Z j) (curr : Y.Recovered Z U) :
    ∃ V, X.Recovered Z V ∧ Y.B.project V = Y.B.project U ∧ Z.B.project V = Z.B.project U := by
  induction h generalizing j U with
  | start => exact ⟨U,curr,rfl,rfl⟩
  | @move i p A c Y _ act ih =>
    have link : Y.Stack (Y.refresh act) 0 := .move .start act
    exact ih (link.append above) ⟨curr.peak,curr.wires,curr.single,curr.rows⟩
  | @push i k Y V T r _ step rev ih =>
    obtain ⟨B,hB,eq,last⟩ := step.recover_layer rev curr above
    have link : Y.Stack V 1 := .push .start step
    obtain ⟨C,hC,old,finalEq⟩ := ih (link.append above) hB
    refine ⟨C,hC,?_,finalEq.trans last⟩
    rw [← eq,← step.projection,← step.projection,old]

theorem restore (h : X.ReversibleStack Z Z i) (agree : Z.Aligned) :
    ∃ V, X.Recovered Z V ∧ Z.B.project V = Z.A := by
  obtain ⟨U,hu,eq⟩ := agree.recover
  obtain ⟨V,hv,last,_⟩ := h.recover .start hu
  exact ⟨V,hv,last.trans eq⟩

theorem exact (h : X.ReversibleStack Z Z i) (agree : Z.Aligned)
    (empty : X.H = ∅) (idProj : ∀ V, X.B.project V = V) (wire : X.L.wire = W.rev) :
    ∃ V, Z.B.project V = Z.A ∧ Feasible W D V ∧ Z.value = eval V K ∧
      Dual.Exact W D K Z.H V := by
  obtain ⟨V,hv,eq⟩ := h.restore agree
  exact ⟨V,eq,hv.exact empty (idProj V) wire⟩

end ReversibleStack

/-- A single paid contraction above a blank system needs no additional
orientation or expansion hypothesis, even at new maximizing words. -/
theorem Step.exact_one {q A c} (step : X.Step T Y r)
    (act : Active Y.L Y.S Y.G q A c) (path : Y.LayerPath q)
    (pos : (Y.refresh act).Positive) (agree : (Y.refresh act).Aligned)
    (empty : X.H = ∅) (idProj : ∀ V, X.B.project V = V) (wire : X.L.wire = W.rev) :
    ∃ V, Y.B.project V = A ∧ Feasible W D V ∧ (Y.refresh act).value = eval V K ∧
      Dual.Exact W D K Y.H V := by
  have hist := ReversibleStack.newest act .start step path pos
  exact hist.exact agree empty idProj wire

end TriangleFree.Search.Position
