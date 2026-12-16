-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalPush
public import TriangleFree.LocalTravel
public import TriangleFree.DecodeStack

@[expose] public section

/-!
Arbitrary paid histories can be continued from the surviving local
projections and their references. At alignment an actual stack of
the remaining steps suffices to realize the original assignment.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Position W D K} {t : Fin n → GateTrack m}

theorem GateTrack.Refs.before {u : GateTrack m} {f : Word m → Word m}
    {S : Finset (Word m)} {F : Word m → ℝ} {L : List (ParitySite m)}
    (refs : (u.across f L).Refs S F) : u.Refs S F := by
  induction L generalizing u f with
  | nil => exact refs
  | cons s L ih =>
    have prev := ih (u := u.push s (key f s)) (f := s.project ∘ f) refs
    intro i p z h c
    obtain ⟨U,hU,hz,hc⟩ := prev _ p _ (.inr ⟨i,z,h,rfl,rfl⟩) c
    refine ⟨U,hU,?_,hc⟩
    unfold extend at hz
    split at hz
    · exact hz.1
    exact hz

theorem PaidPath.extend_prices (hist : X.PaidPath Z) (track : X.PriceTracked t) :
    ∃ u : Fin n → GateTrack m, X.GateStack (fun v => (u v).keys) Z ∧ Z.PriceTracked u ∧
      (∀ v, (t v).keys ⊆ (u v).keys) ∧
      ∀ v F, (u v).Refs (D v) F → (t v).Refs (D v) F := by
  induction hist with
  | start => exact ⟨t,.start,track,fun _ => Finset.Subset.refl _,fun _ _ h => h⟩
  | switch prev act ih =>
    obtain ⟨u,path,hu,inc,sub⟩ := ih
    exact ⟨u,.move path act,hu.switch prev.positive act,inc,sub⟩
  | move _ tr pos ih =>
    obtain ⟨u,path,hu,inc,sub⟩ := ih
    exact ⟨u,path.trace tr,hu.move tr pos,inc,sub⟩
  | @insert A B C j i T r prev step tr pos ih =>
    obtain ⟨u,path,hu,inc,sub⟩ := ih
    let w (v) := (u v).across (A.B.f v) (T.sites A.A v)
    have more (v) : (u v).keys ⊆ (w v).keys := fun _ h =>
      (step.keys_add _ _ _).mpr (.inl h)
    have fresh (v) (s) (hs : s ∈ T.sites A.A v) : A.gateKey B v s ∈ (w v).keys :=
      (step.keys_add _ _ _).mpr (.inr ⟨s,hs,rfl⟩)
    have before : X.GateStack (fun v => (w v).keys) A := path.mono more
    exact ⟨w,(before.push step fresh).trace tr,(hu.step prev.positive step).move tr pos,
      fun v => (inc v).trans (more v),fun v F refs => sub _ _ refs.before⟩

theorem GateStack.price_exact (hist : P.GateStack (fun v => (t v).keys) Z) (base : P.Bare)
    (track : Z.PriceTracked t) (pos : Z.Positive) (agree : Z.Aligned) :
    ∃ A, Z.B.project A = Z.A ∧ Feasible W D A ∧ Z.value = eval A K ∧ Dual.Exact W D K Z.H A := by
  obtain ⟨_,path⟩ := hist.decode (track.exposure pos)
  exact path.exact agree base.empty base.identity base.wire

theorem PriceTracked.return_to (track : X.PriceTracked t) {q A c}
    (act : Active X.L X.S X.G q A c) (pos : (X.refresh act).Positive)
    (refs : ∀ v, (t v).Refs (D v) ((X.refresh act).paid v)) :
    (X.refresh act).PriceTracked t :=
  .of_refs (fun v => (track.locally v).refresh act) track.slots track.marked refs pos

theorem PriceTracked.resume (track : X.PriceTracked t) (path : X.PaidPath Y)
    (tr : Y.Trace Z k) {q A c} (act : Active X.L X.S X.G q A c)
    (pos : (X.refresh act).Positive) (same : (X.refresh act).paid = Z.paid) :
    (X.refresh act).PriceTracked t := by
  obtain ⟨_,_,next,_,sub⟩ := path.extend_prices track
  refine track.return_to act pos ?_
  rw [same]
  exact fun v => sub _ _ ((next.end_trace tr).refs v)

end TriangleFree.Search.Position
