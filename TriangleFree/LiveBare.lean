-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveEpisodes
public import TriangleFree.LiveTop

@[expose] public section

/-!
When an expiration occurs with just one row in the history, the
latest layer is the whole stack. Reopen it and continue the same
phase to a repair. The new base can have nonzero skew prices.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {Z : Assignment n m}

structure Bare (P : Position W D K) : Prop where
  empty : P.H = ∅
  groups : P.L.groups = ∅
  identity : ∀ A, P.B.project A = A
  wire : P.L.wire = W.rev

theorem Blank.bare (h : P.Blank) : P.Bare := ⟨h.empty,h.groups,h.identity,h.wire⟩

theorem Bare.refresh (h : P.Bare) {q A c} (act : Active P.L P.S P.G q A c) :
    (P.refresh act).Bare := ⟨h.empty,h.groups,h.identity,h.wire⟩

theorem Bare.no_rows (h : P.Bare) (hist : P.PaidPath X) (empty : X.H = ∅) : X.Bare := by
  rcases hist.latest with suffix | ⟨B,C,j,T,r,_,step,s⟩
  · obtain ⟨_,_,_,act,rfl,_⟩ := suffix
    exact h.refresh act
  have size := step.size
  rw [← s.rows,empty,Finset.card_empty] at size
  omega

theorem Stopped.one (stop : P.Stopped X a bad V) (bare : P.Bare)
    (small : V.H.card ≤ 1) :
    ∃ (U : Position W D K) (z : Port n m ⊕ Port n m)
      (hz : U.bits z ≠ U.bits (U.L.mate z)), U.Bare ∧ V.SameFaults U ∧ U.paid = V.paid ∧
        U.value = V.value ∧ U.Positive ∧ U.Eligible z hz ∧ X.SameTargets a bad U z hz := by
  obtain ⟨B,C,j,T,r,paid,step,tail,release,last⟩ := stop.top bare.groups
  rw [tail.rows,step.size] at small
  have base := bare.no_rows paid (Finset.card_eq_zero.mp (by omega))
  rcases last with ⟨zero,sole⟩ | ⟨g,hg,_⟩
  · obtain ⟨U,h,more⟩ := release zero
    obtain ⟨z,hz,ok,same⟩ := more sole
    refine ⟨U,z,hz,?_,h.faults,h.paid,h.value,h.positive.mpr sole,ok,same⟩
    obtain ⟨_,_,act,rfl⟩ := h.actual
    exact base.refresh act
  have old := (T.mem_untouched.mp hg).1
  simp [base.groups] at old

/-- Keep the predecessors on both sides of the reset. -/
def Reset (P X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (U : Position W D K)
    (z : Port n m ⊕ Port n m) (hz : U.bits z ≠ U.bits (U.L.mate z)) : Prop :=
  ∃ (V : Position W D K) (s t : ℕ), X.LiveRun a bad V s t ∧ P.Stopped X a bad V ∧
    V.H.card ≤ 1 ∧ U.Bare ∧ V.SameFaults U ∧ U.paid = V.paid ∧
    U.value = V.value ∧ U.Positive ∧ U.Eligible z hz ∧ X.SameTargets a bad U z hz

theorem Reset.finish {hz : U.bits b ≠ U.bits (U.L.mate b)}
    (reset : P.Reset X a bad U b hz) (ready : X.Ready a bad) (feas : Feasible W D Z) :
    ∃ (Y V : Position W D K) (i k : ℕ), U.LiveRun b hz Y i k ∧ U.PaidPath V ∧
      X.Resolved a bad V ∧ V.value = Y.value := by
  obtain ⟨_,_,_,_,_,_,base,_,_,_,pos,ok,same⟩ := reset
  obtain ⟨Y,i,k,run⟩ := (PhasePath.start ok).complete feas
  rcases run.history (.start pos ok.witnesses) with ⟨V,paid,repair,eq⟩ | stop
  · exact ⟨Y,V,i,k,run,paid,repair.before same ready ok.toReady,eq⟩
  obtain ⟨g,hg,_⟩ := stop.1.old_group
  simp [base.groups] at hg

end TriangleFree.Search.Position
