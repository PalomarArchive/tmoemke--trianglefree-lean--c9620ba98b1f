-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertRecoverLayer

@[expose] public section

/-!
An aligned real terminal position yields an original feasible solution
by decoding along certified cuts. The cuts need not occur as positions
of the actual price trajectory. The maximizing score used throughout is
the terminal paid score on the original words.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (ones_eq_one)

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Cut W D K} {U : Assignment n m}
    {T : X.L.Round k} {r : Port n m}

/-- The steps are those of a stack, equipped with the single-site law
at the common terminal score of Z. Only the steps in the chosen
history need carry the law. -/
inductive ReversibleStack (X Z : Cut W D K) : Cut W D K → ℕ → Prop
  | start : ReversibleStack X Z X 0
  | move {i : ℕ} {p : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}
      {Y : Cut W D K} (prev : ReversibleStack X Z Y i)
      (act : Light Y.L Y.S Y.G p A c) : ReversibleStack X Z (Y.refresh act) i
  | push {i k : ℕ} {Y V : Cut W D K} {T : Y.L.Round k} {r : Port n m}
      (prev : ReversibleStack X Z Y i) (step : Y.Step T V r) (rev : Y.Reversible T V Z) :
      ReversibleStack X Z V (i+1)

namespace ReversibleStack

theorem stack (h : X.ReversibleStack Z Y i) : X.Stack Y i := by
  induction h with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ step _ ih => exact .push ih step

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

variable {E : Position W D K}

theorem restore (h : X.ReversibleStack E.cut E.cut i) (agree : E.Aligned) :
    ∃ V, X.Recovered E.cut V ∧ E.B.project V = E.A := by
  obtain ⟨U,hu,eq⟩ := agree.recover
  have init : E.cut.Recovered E.cut U := ⟨hu.peak,hu.wires,hu.single,hu.rows⟩
  obtain ⟨V,hv,last,_⟩ := h.recover .start init
  exact ⟨V,hv,last.trans eq⟩

theorem exact (h : X.ReversibleStack E.cut E.cut i) (agree : E.Aligned)
    (empty : X.H = ∅) (idProj : ∀ V, X.B.project V = V) (wire : X.L.wire = W.rev) :
    ∃ V, E.B.project V = E.A ∧ Feasible W D V ∧ E.value = eval V K ∧
      Dual.Exact W D K E.H V := by
  obtain ⟨V,hv,eq⟩ := h.restore agree
  have feas : Feasible W D V := by
    refine ⟨fun v => (hv.peak v).1,fun p => ?_⟩
    have e := hv.wires p
    rwa [idProj,wire] at e
  have cost := (E.slack_iff feas).mpr ⟨hv.peak,fun a ha _ => (ones_eq_one _ _).mp
    (hv.rows a ha (by simp [empty]))⟩
  exact ⟨V,eq,feas,cost,E.exact_of_value feas cost⟩

end ReversibleStack
end TriangleFree.Search.Cut
