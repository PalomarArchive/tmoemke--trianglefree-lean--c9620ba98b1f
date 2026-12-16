-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DecodeStack
public import TriangleFree.DecodeTrack
public import TriangleFree.LocalExpose

@[expose] public section

/-!
A paid history from a bare system has a single collection of gate
exposures for all its layers. This gives reversible visits at every
cut and exact recovery of a solution at every aligned terminal
position, with no restriction on the arity or the number of visits.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z U P : Position W D K} {T : X.L.Round j} {r : Port n m}
    {t : Fin n → GateTrack m}

theorem Tracked.exposure (track : Z.Tracked t) (pos : Z.Positive) (v : Fin n) :
    Z.GateExposure v (t v).keys := by
  obtain ⟨a,shape,le⟩ := track.locally v
  exact shape.expose (fun _ hp => GateTrack.mem_keys.mp hp)
    (fun i hi => (pos _ ((track.paths v).marked i hi)).trans_le (le i hi))
    (track.paths v).refs

theorem PaidPath.split_exposure (hist : X.PaidPath Z) (before : P.PaidPath X) (base : P.Bare) :
    ∃ π, P.GateStack π X ∧ X.GateStack π Z ∧ ∀ v, Z.GateExposure v (π v) := by
  obtain ⟨t,path,track⟩ := before.tracked base
  obtain ⟨u,tail,after,inc⟩ := hist.extend_track track
  exact ⟨fun v => (u v).keys,path.mono inc,tail,after.exposure hist.positive⟩

theorem PaidPath.gate_exposure (hist : P.PaidPath Z) (base : P.Bare) :
    ∃ π, P.GateStack π Z ∧ ∀ v, Z.GateExposure v (π v) := by
  obtain ⟨t,path,track⟩ := hist.tracked base
  exact ⟨fun v => (t v).keys,path,track.exposure hist.positive⟩

theorem Step.reversible_paid (step : X.Step T Y r) (before : P.PaidPath X)
    (base : P.Bare) (tr : Y.Trace U k) (hist : U.PaidPath Z) :
    X.Reversible T Y Z := by
  obtain ⟨t,_,track⟩ := before.tracked base
  let next (v) := (t v).across (X.B.f v) (T.sites X.A v)
  have pos : U.Positive := by
    induction hist with
    | start pos => exact pos
    | switch _ _ ih => exact ih
    | move _ _ _ ih => exact ih
    | insert _ _ _ _ ih => exact ih
  have reached : U.Tracked next := (track.step before.positive step).move tr pos
  obtain ⟨u,path,after,inc⟩ := hist.extend_track reached
  have link : Y.GateStack (fun v => (u v).keys) U := GateStack.trace .start tr
  exact step.decode (fun v s hs => inc v ((step.keys_add _ _ _).mpr (.inr ⟨s,hs,rfl⟩)))
    (link.append path) (after.exposure hist.positive)

theorem PaidPath.decode (hist : P.PaidPath Z) (base : P.Bare) : ∃ i, P.ReversibleStack Z Z i := by
  obtain ⟨_,path,ex⟩ := hist.gate_exposure base
  exact path.decode ex

theorem GateStack.exact (hist : P.GateStack (fun v => (t v).keys) Z) (base : P.Bare)
    (track : Z.Tracked t) (pos : Z.Positive) (agree : Z.Aligned) :
    ∃ A, Z.B.project A = Z.A ∧ Feasible W D A ∧ Z.value = eval A K ∧ Dual.Exact W D K Z.H A := by
  obtain ⟨_,path⟩ := hist.decode (track.exposure pos)
  exact path.exact agree base.empty base.identity base.wire

theorem PaidPath.exact (hist : P.PaidPath Z) (base : P.Bare) (agree : Z.Aligned) :
    ∃ A, Z.B.project A = Z.A ∧ Feasible W D A ∧ Z.value = eval A K ∧ Dual.Exact W D K Z.H A := by
  obtain ⟨_,path⟩ := hist.decode base
  exact path.exact agree base.empty base.identity base.wire

end TriangleFree.Search.Position
