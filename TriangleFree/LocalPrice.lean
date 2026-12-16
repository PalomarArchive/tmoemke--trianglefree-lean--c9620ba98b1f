-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalExpose
public import TriangleFree.DecodeTrack

@[expose] public section

/-!
A history invariant that needs only the local projection, current
cumulative fees, and two maximizing reference words per path.
No previously chosen path views have to be kept after a removal.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P : Position W D K} {v : Fin n} {i : Fin m}
    {p : GateKey m} {z : Word m → Prop} {A : Word m}
    {t : Fin n → GateTrack m}

structure PriceTracked (X : Position W D K) (t : Fin n → GateTrack m) : Prop where
  locally : ∀ v, X.Locally v (t v)
  slots : ∀ v i, (t v).atSlot i → X.L.marked (v,i)
  marked : ∀ v i, X.L.marked (v,i) → ∃ p ∈ (t v).keys, p.2 = fun B => X.B.f v B i
  start : ∀ v i p z, t v i p z → ∀ c : Bool, ∃ U, MaxWord (D v) (X.paid v) U ∧
    z U ∧ p.1 U = c ∧ (X.p (v,i) = 0 → X.B.f v U = X.A v)

theorem Tracked.prices (track : X.Tracked t) : X.PriceTracked t := by
  refine ⟨track.locally,fun v => (track.paths v).marked,track.marked,?_⟩
  intro v i p z ok c
  obtain ⟨_,_,_,start,eq⟩ := track.paths v i p z ok
  obtain ⟨U,hu,hz,hc,same⟩ := start 0 c
  exact ⟨U,hu,(eq U).mpr (fun j => hz j (Fin.zero_le _)),by simpa [branchBit] using hc,same⟩

theorem PriceTracked.of_refs (loc : ∀ v, X.Locally v (t v))
    (slots : ∀ v i, (t v).atSlot i → X.L.marked (v,i))
    (marked : ∀ v i, X.L.marked (v,i) → ∃ p ∈ (t v).keys, p.2 = fun B => X.B.f v B i)
    (refs : ∀ v, (t v).Refs (D v) (X.paid v)) (pos : X.Positive) :
    X.PriceTracked t := by
  refine ⟨loc,slots,marked,?_⟩
  intro v i p z h c
  obtain ⟨U,hU,hz,hc⟩ := refs v _ _ _ h c
  exact ⟨U,hU,hz,hc,fun e => ((pos _ (slots _ _ ⟨p,z,h⟩)).ne' e).elim⟩

namespace PriceTracked
variable (track : X.PriceTracked t)
include track

theorem refs (v) : (t v).Refs (D v) (X.paid v) := by
  intro i p z h c
  obtain ⟨U,hU,hz,hc,_⟩ := track.start v _ _ _ h c
  exact ⟨U,hU,hz,hc⟩

theorem choose (h : t v i p z) (positive : 0 < X.p (v,i))
    (peak : MaxWord (D v) (X.paid v) A) (off : X.B.f v A i = false) (b : Bool) :
    ∃ B, MaxWord (D v) (X.paid v) B ∧ X.B.f v B = X.B.f v A ∧ z B ∧ p.1 B = b := by
  obtain ⟨a,shape,bound⟩ := track.locally v
  refine shape.branch (h := fun _ => 0) (fun _ => (add_zero _).symm) ?_
    (positive.trans_le (bound i ⟨_,_,h⟩)) h peak off b
  intro q w hq c
  obtain ⟨U,hU,hw,hc⟩ := track.refs v i q w hq c
  exact ⟨U,hU,hw,hc,fun _ _ _ _ => le_rfl⟩

theorem witnesses : X.Witnessed := by
  rintro ⟨v,i⟩ mark
  obtain ⟨_,shape,_⟩ := track.locally v
  obtain ⟨p,hp,e⟩ := track.marked v i mark
  obtain ⟨j,w,h⟩ := mem_keys.mp hp
  obtain ⟨U,peak,zero,_⟩ := track.refs v j p w h false
  have off := shape.beneath h U zero
  rw [e] at off
  exact ⟨U,peak,off⟩

theorem exposure (pos : X.Positive) (v : Fin n) : X.GateExposure v (t v).keys := by
  obtain ⟨_,shape,bound⟩ := track.locally v
  exact shape.expose (fun _ h => mem_keys.mp h)
    (fun i hi => (pos _ (track.slots v i hi)).trans_le (bound i hi)) (track.refs v)

theorem switch (pos : X.Positive) {B c} (act : Active X.L X.S X.G X.p B c) :
    (X.refresh act).PriceTracked t := by
  have eq : (X.refresh act).paid = X.paid := by
    funext w U
    rw [paid,paid,(X.refresh act).payment.full,X.payment.full]
    rfl
  refine of_refs (fun v => (track.locally v).refresh act) track.slots track.marked ?_ pos
  intro v
  rw [eq]
  exact track.refs v

end PriceTracked
end TriangleFree.Search.Position
