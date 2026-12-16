-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DecodeKeys
public import TriangleFree.LocalAcross
public import TriangleFree.LiveBare

@[expose] public section

/-!
Maintain all gate records simultaneously through one paid history.
A prefix and its continuation use the same names. In particular any
mark at the prefix has an original maximizing zero witness at the
endpoint of a final price segment on the later layout.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Position W D K} {v : Fin n} {B : Word m}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}
    {t : Fin n → GateTrack m}

structure Tracked (X : Position W D K) (t : Fin n → GateTrack m) : Prop where
  paths : ∀ v, (t v).Paths X v
  locally : ∀ v, X.Locally v (t v)
  marked : ∀ v i, X.L.marked (v,i) → ∃ p ∈ (t v).keys, p.2 = fun B => X.B.f v B i
  off : ∀ v i p z, t v i p z → ∀ A, z A → p.2 A = false

theorem Bare.tracked (base : P.Bare) : P.Tracked (fun _ => GateTrack.empty m) := by
  refine ⟨GateTrack.empty_paths P,fun v => ?_,?_,fun _ _ _ _ h => False.elim h⟩
  · have eq : P.B.f v = id := funext fun B => congrFun (base.identity (fun _ => B)) v
    exact ⟨fun i => P.p (v,i),.start eq (P.payment.fiber v)
      (by rw [← P.B.dom]; exact P.exchange v),fun _ _ => le_rfl⟩
  intro v i h
  obtain ⟨g,hg,_⟩ := h
  simp [base.groups] at hg

namespace Tracked
variable (track : X.Tracked t)
include track

theorem switch (pos : X.Positive) {A c} (act : Active X.L X.S X.G X.p A c) :
    (X.refresh act).Tracked t :=
  ⟨fun v => (track.paths v).switch pos act,fun v => (track.locally v).refresh act,
    track.marked,track.off⟩

theorem move (tr : X.Trace Y k) (pos : Y.Positive) : Y.Tracked t := by
  obtain ⟨q,act,rfl⟩ := tr.as_refresh
  exact ⟨fun v => (track.paths v).move tr pos,fun v => (track.locally v).refresh act,
    track.marked,track.off⟩

theorem step (pos : X.Positive) (h : X.Step T Y r) :
    Y.Tracked (fun v => (t v).across (X.B.f v) (T.sites X.A v)) :=
  ⟨fun v => (track.paths v).step pos h,
    fun v => h.local_push (track.locally v) (track.paths v).marked pos,
    fun v => h.marked_key (track.marked v),
    fun v => GateTrack.Bottom.across (track.off v) _ _ (T.sites_pairwise X.A v)⟩

theorem endpoint {d l} (seg : X.LiveSegment d l) (v) (p) (hp : p ∈ (t v).keys) :
    ∃ U, MaxWord (D v) ((X.refresh (seg.keep l seg.positive.le le_rfl)).paid v) U ∧ p.2 U = false :=
  (track.paths v).endpoint (track.off v) seg hp

end Tracked

namespace PaidPath

theorem extend_track (hist : X.PaidPath Z) (track : X.Tracked t) :
    ∃ t' : Fin n → GateTrack m, X.GateStack (fun v => (t' v).keys) Z ∧
      Z.Tracked t' ∧ ∀ v, (t v).keys ⊆ (t' v).keys := by
  induction hist with
  | start => exact ⟨t,.start,track,fun _ => Finset.Subset.refl _⟩
  | switch prev act ih =>
    obtain ⟨u,path,hu,inc⟩ := ih
    exact ⟨u,.move path act,hu.switch prev.positive act,inc⟩
  | move _ tr pos ih =>
    obtain ⟨u,path,hu,inc⟩ := ih
    exact ⟨u,path.trace tr,hu.move tr pos,inc⟩
  | @insert A B C j i T r prev step tr pos ih =>
    obtain ⟨u,path,hu,inc⟩ := ih
    let w (v) := (u v).across (A.B.f v) (T.sites A.A v)
    have more (v) : (u v).keys ⊆ (w v).keys := fun _ h =>
      (step.keys_add _ _ _).mpr (.inl h)
    have keys (v) (s) (hs : s ∈ T.sites A.A v) : A.gateKey B v s ∈ (w v).keys :=
      (step.keys_add _ _ _).mpr (.inr ⟨s,hs,rfl⟩)
    have before : X.GateStack (fun v => (w v).keys) A := path.mono more
    exact ⟨w,(before.push step keys).trace tr,(hu.step prev.positive step).move tr pos,
      fun v => (inc v).trans (more v)⟩

theorem tracked (hist : P.PaidPath Z) (base : P.Bare) :
    ∃ t : Fin n → GateTrack m, P.GateStack (fun v => (t v).keys) Z ∧ Z.Tracked t := by
  obtain ⟨u,st,hu,_⟩ := hist.extend_track base.tracked
  exact ⟨u,st,hu⟩

theorem old_witness (hist : X.PaidPath Z) (before : P.PaidPath X) (base : P.Bare)
    {d l} (seg : Z.LiveSegment d l) (v i) (mark : X.L.marked (v,i)) :
    ∃ U, MaxWord (D v) ((Z.refresh (seg.keep l seg.positive.le le_rfl)).paid v) U ∧
      X.B.f v U i = false := by
  obtain ⟨t,_,track⟩ := before.tracked base
  obtain ⟨u,_,after,inc⟩ := hist.extend_track track
  obtain ⟨p,hp,e⟩ := track.marked v i mark
  obtain ⟨U,hu,h⟩ := after.endpoint seg _ _ (inc v hp)
  rw [e] at h
  exact ⟨U,hu,h⟩

end PaidPath
end TriangleFree.Search.Position
