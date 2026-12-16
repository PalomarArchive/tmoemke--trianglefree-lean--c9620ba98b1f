-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalProjection

@[expose] public section

/-!
Repeated use of an analytically valid projection history. Between
resets any paid history can be followed. A reset can retain visits
created after discarded ones. It requires a static replay of the
surviving projections with the same paid score and positive prices.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y V : Position W D K} {L R : Fin n → List (ParitySite m)}

structure Replay (P X : Position W D K) (L : Fin n → List (ParitySite m)) : Prop where
  static : P.ProjectionHistory X L
  track : X.PriceTracked (forestAt L)

namespace Replay

theorem start (base : P.Bare) : P.Replay P (fun _ => []) :=
  ⟨.start base,base.tracked.prices⟩

theorem reset (last : V.PriceEndpoint (forestAt R)) (hist : P.ProjectionHistory X L)
    (keep : ∀ v, GateTrack.Retains (R v) (L v)) (score : X.paid = V.paid)
    (pos : X.Positive) : P.Replay X L := ⟨hist,hist.reset last keep score pos⟩

variable (h : P.Replay X L)
include h

theorem exact (pos : X.Positive) (agree : X.Aligned) :
    ∃ A, X.B.project A = X.A ∧ Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A :=
  h.static.gates.price_exact h.static.bare h.track pos agree

theorem move (tr : X.Trace Y k) (pos : Y.Positive) : P.Replay Y L := by
  obtain ⟨_,act,rfl⟩ := tr.as_refresh
  exact ⟨.move h.static act,h.track.move tr pos⟩

theorem push {T : X.L.Round k} {r} (pos : X.Positive) (step : X.Step T Y r) :
    P.Replay Y (fun v => L v ++ T.sites X.A v) := by
  refine ⟨.push h.static pos step,?_⟩
  rw [h.static.append (T.sites X.A)]
  exact h.track.step pos step

theorem follow (paid : X.PaidPath Y) :
    ∃ R, P.Replay Y R ∧ ∀ v, ∃ M, R v = L v ++ M := by
  induction paid with
  | start => exact ⟨L,h,fun _ => ⟨[],by simp⟩⟩
  | switch prev act ih =>
    obtain ⟨R,old,append⟩ := ih
    exact ⟨R,⟨.move old.static act,old.track.switch prev.positive act⟩,append⟩
  | move _ tr pos ih =>
    obtain ⟨R,old,append⟩ := ih
    exact ⟨R,old.move tr pos,append⟩
  | @insert A B C j i T r prev step tr pos ih =>
    obtain ⟨R,old,append⟩ := ih
    refine ⟨_,(old.push prev.positive step).move tr pos,fun v => ?_⟩
    obtain ⟨M,eq⟩ := append v
    exact ⟨M ++ T.sites A.A v,by rw [eq,List.append_assoc]⟩

theorem endpoint (tr : X.Trace V k) : V.PriceEndpoint (forestAt L) :=
  h.track.end_trace tr

end Replay
end TriangleFree.Search.Position
