-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePhaseEnd

@[expose] public section

/-!
Run the actual search, allowing arbitrarily many changes of the
maximizing words and contractions. Stop at a root repair or the first
vanishing charge. No positive lower bound on the step size is used.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {hv : V.bits b ≠ V.bits (V.L.mate b)} {Z : Assignment n m}

theorem PhasePath.origin (path : X.PhasePath a bad Y b hy i k) : X.Eligible a bad := by
  induction path with
  | start h => exact h
  | push _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- All the price traces, including the last, carry their directions.
The last layout has either met an expiring fee or admitted a repair.
A hit on the first search after insertion can require immediate undo. -/
inductive LiveRun (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) : Position W D K → ℕ → ℕ → Prop
  | expires {Y V : Position W D K} {b : Port n m ⊕ Port n m}
      {hy : Y.bits b ≠ Y.bits (Y.L.mate b)} {i k l : ℕ}
      (path : X.PhasePath a bad Y b hy i k)
      (tr : Y.Trace V l) (guided : Y.Guided b V l) (budget : l ≤ width n m)
      (quiet : l ≠ 0 → Y.Quiet b hy) (endpt : Y.Expires b V l) :
      LiveRun X a bad V i (k+l)
  | repair {Y V : Position W D K} {b : Port n m ⊕ Port n m}
      {hy : Y.bits b ≠ Y.bits (Y.L.mate b)} {hv : V.bits b ≠ V.bits (V.L.mate b)}
      {i k l : ℕ} {A c}
      (path : X.PhasePath a bad Y b hy i k)
      (tr : Y.Trace V l) (guided : Y.Guided b V l) (budget : l ≤ width n m)
      (quiet : l ≠ 0 → Y.Quiet b hy) (endpt : V.Eligible b hv)
      (event : ((V.net b hv).Collision ∧ V.Positive) ∨
        (¬(V.net b hv).Collision ∧ (V.net b hv).Hit))
      (act : Active V.L V.S V.G V.p A c) (repair : V.Resolved b hv (V.refresh act)) :
      LiveRun X a bad (V.refresh act) i (k+l)

namespace LiveRun
variable (run : X.LiveRun a bad U i k)
include run

theorem bound : k ≤ (i+1) * width n m := by
  rw [Nat.succ_mul]
  cases run with
  | expires path _ _ le _ _ => exact Nat.add_le_add path.bound le
  | repair path _ _ le _ _ _ _ _ => exact Nat.add_le_add path.bound le

theorem stack : X.Stack U i := by
  cases run with
  | expires path tr _ _ _ _ => exact tr.stack path.stack
  | repair path tr _ _ _ _ _ act _ => exact .move (tr.stack path.stack) act

theorem witnessed : U.Witnessed := by
  cases run with
  | expires path tr _ _ _ _ => exact tr.witnessed path.eligible.witnesses
  | repair _ _ _ _ _ next _ _ _ => exact next.witnesses

omit run in
private theorem final_le (path : X.PhasePath a bad Y b hy i k) (tr : Y.Trace V l) :
    V.value ≤ X.value ∧ (k+l ≠ 0 → V.value < X.value) := by
  refine ⟨tr.descent.1.trans path.descent.1,fun ne => ?_⟩
  by_cases zero : k = 0
  · exact (tr.descent.2 (by omega)).trans_le path.descent.1
  exact tr.descent.1.trans_lt (path.descent.2 zero)

theorem descent : U.value ≤ X.value ∧ (k ≠ 0 → U.value < X.value) := by
  cases run with
  | expires path tr _ _ _ _ => exact final_le path tr
  | @repair _ V _ _ _ _ _ _ _ _ path tr _ _ _ _ _ act _ =>
    rw [(V.stable_switch act).1]
    exact final_le path tr

theorem finish : X.PhaseEnd a bad U := by
  cases run with
  | @expires Y V b hy _ _ _ path _ _ _ _ last =>
    obtain ⟨P,j,h,d,t,seg,tr,q,vanish,eq,_⟩ := last
    exact .inr ⟨P,b,h,d,t,seg,q,path.fixed.trans (tr.fixed h),vanish,eq⟩
  | @repair _ _ _ _ hv _ _ _ _ _ path tr _ _ _ next event act h =>
    exact .inl (next.repaired path.origin.toReady (path.fixed.trans (tr.fixed hv)) act h
      (event.imp And.right And.right))

end LiveRun

/-- Each recursive call has consumed at least one live real port.
The search inside a single call is bounded independently by the
reached inputs and the decreasing dormant centers. -/
theorem PhasePath.complete (path : X.PhasePath a bad Y b hy i k)
    (feas : Feasible W D Z) : ∃ U j t, X.LiveRun a bad U j t := by
  suffices ∀ f : ℕ, ∀ {Y : Position W D K} {b : Port n m ⊕ Port n m}
      {hy : Y.bits b ≠ Y.bits (Y.L.mate b)} {i k : ℕ},
      X.PhasePath a bad Y b hy i k → Y.L.count < f →
      ∃ U j t, X.LiveRun a bad U j t from this _ path (Nat.lt_succ_self _)
  intro f
  induction f with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ f ih =>
    intro Y b hy i k path count
    obtain ⟨V,l,tr,_,quiet,out,budget,guided⟩ := path.eligible.toReady.guided feas
    rcases out with ⟨hv,ready,pos,event⟩ | last
    · have next := path.eligible.trace tr ready pos
      rcases event with col | ⟨clear,hit⟩
      · have positive := next.positive col
        obtain ⟨A,c,act,kept,free | ⟨j,T,r,U,step,_,new,fixed⟩⟩ := ready.collision col positive
        · exact ⟨_,_,_,.repair path tr guided budget quiet next (.inl ⟨col,positive⟩)
            act (ready.resolved_free act kept free)⟩
        have push := path.push tr guided budget quiet positive col kept step
          (ready.step_targets step new fixed)
        apply ih push
        have less : U.L.count < V.L.count := step.smaller
        rw [tr.layout] at less
        exact less.trans_le (Nat.le_of_lt_succ count)
      obtain ⟨A,c,act,done⟩ := ready.resolved_hit hit clear
      exact ⟨_,_,_,.repair path tr guided budget quiet next (.inr ⟨clear,hit⟩) act done⟩
    exact ⟨_,_,_,.expires path tr guided budget quiet last⟩

theorem Eligible.run (h : X.Eligible a bad) (feas : Feasible W D Z) :
    ∃ Y i k, X.LiveRun a bad Y i k ∧ X.Stack Y i ∧ i ≤ X.L.count ∧ Y.Witnessed ∧
      Y.value ≤ X.value ∧ (k ≠ 0 → Y.value < X.value) ∧ X.PhaseEnd a bad Y := by
  obtain ⟨Y,i,k,run⟩ := (PhasePath.start h).complete feas
  exact ⟨Y,i,k,run,run.stack,(Nat.le_add_left _ _).trans run.stack.accounting.1,
    run.witnessed,run.descent.1,run.descent.2,run.finish⟩

theorem Resumed.run (res : X.Resumed) (feas : Feasible W D Z) :
    ∃ a, ∃ bad, X.Eligible a bad ∧ ∃ Y i k, X.LiveRun a bad Y i k ∧ X.Stack Y i ∧
      i ≤ X.L.count ∧ k ≤ (i+1)*width n m ∧ Y.Witnessed ∧ Y.value ≤ X.value ∧
      (k ≠ 0 → Y.value < X.value) ∧ X.PhaseEnd a bad Y := by
  obtain ⟨a,bad,h⟩ := res.eligible
  obtain ⟨Y,i,k,run,stack,le,wit,desc,strict,finish⟩ := h.run feas
  exact ⟨a,bad,h,Y,i,k,run,stack,le,run.bound,wit,desc,strict,finish⟩

end TriangleFree.Search.Position
