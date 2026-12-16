-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalPrice

@[expose] public section

/-!
A single surviving zero reference transports a whole path through
a price segment. The endpoint may have many zero charges. No
choice for a newly maximizing exterior at that endpoint is assumed.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {t : Fin n → GateTrack m}
    {d : Port n m → ℝ} {l : ℝ}

structure PriceEndpoint (X : Position W D K) (t : Fin n → GateTrack m) : Prop where
  locally : ∀ v, X.Locally v (t v)
  slots : ∀ v i, (t v).atSlot i → X.L.marked (v,i)
  marked : ∀ v i, X.L.marked (v,i) → ∃ p ∈ (t v).keys, p.2 = fun B => X.B.f v B i
  refs : ∀ v, (t v).Refs (D v) (X.paid v)

theorem PriceEndpoint.positive (last : X.PriceEndpoint t) (pos : X.Positive) :
    X.PriceTracked t := .of_refs last.locally last.slots last.marked last.refs pos

theorem PriceEndpoint.bottom (last : X.PriceEndpoint t) (v) (p) (hp : p ∈ (t v).keys) :
    ∃ U, MaxWord (D v) (X.paid v) U ∧ p.2 U = false := by
  obtain ⟨_,shape,_⟩ := last.locally v
  obtain ⟨i,z,h⟩ := mem_keys.mp hp
  obtain ⟨U,hu,hz,_⟩ := last.refs v i p z h false
  exact ⟨U,hu,shape.beneath h U hz⟩

namespace PriceTracked
variable (track : X.PriceTracked t)
include track

theorem along (seg : X.LiveSegment d l) (s : ℝ) (hs : 0 ≤ s) (hsl : s ≤ l) :
    (X.refresh (seg.keep s hs hsl)).PriceEndpoint t := by
  refine ⟨fun v => (track.locally v).refresh _,track.slots,track.marked,?_⟩
  intro v i p z h c
  have mark := track.slots v i ⟨_,_,h⟩
  rcases (X.now.funds.nonneg _ mark).eq_or_lt with zero | pos
  · obtain ⟨U,hu,hz,hc,same⟩ := track.start v i p z h c
    exact ⟨U,seg.keep_reference v U hu (same zero.symm) s hs hsl,hz,hc⟩
  obtain ⟨V,hV,off,keep⟩ := seg.common _ mark
  obtain ⟨U,hU,e,hz,hc⟩ := track.choose h pos hV off c
  exact ⟨U,same_fiber_step (G := fun Z => s * pay (fun i => d (v,i)) Z)
    hV (keep s hs hsl) hU e (fun B _ => X.along_paid _ v B),hz,hc⟩

theorem end_trace (tr : X.Trace Y k) : Y.PriceEndpoint t := by
  induction tr with
  | start => exact ⟨track.locally,track.slots,track.marked,track.refs⟩
  | @extend Z i d l prev pos seg ih =>
    have before : Z.PriceTracked t := by
      by_cases empty : i = 0
      · rwa [prev.zero empty]
      exact ih.positive (pos empty)
    exact before.along seg _ seg.positive.le le_rfl

theorem move (tr : X.Trace Y k) (pos : Y.Positive) : Y.PriceTracked t :=
  (track.end_trace tr).positive pos

end PriceTracked
end TriangleFree.Search.Position
