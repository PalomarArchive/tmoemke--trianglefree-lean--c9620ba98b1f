-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchState
public import TriangleFree.LiveOpening
public import TriangleFree.PathRecover

@[expose] public section

/-!
Finish a batch when the retained prefix has strictly positive
charges. Every active mark has a maximizing zero witness from its
tracked bottom key. No zero row of the event can remain.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z V : Position W D K} {t : Fin n → GateTrack m}

theorem Tracked.witnessed (track : X.Tracked t) : X.Witnessed := by
  rintro ⟨v,i⟩ mark
  obtain ⟨p,hp,e⟩ := track.marked v i mark
  obtain ⟨j,z,h⟩ := GateTrack.mem_keys.mp hp
  obtain ⟨U,hu,hz,_⟩ := (track.paths v).refs j p z h false
  exact ⟨U,hu,(congrFun e U).symm.trans (track.off v j p z h U hz)⟩

namespace BatchState
variable (s : Y.BatchState Z V) (pos : ∀ a ∈ Y.H, 0 < V.payment.fee a)
include s pos

theorem funded : (Y.refresh s.now).FundedRows :=
  fun a ha => (pos _ ha).trans_eq (s.fees a ha).symm

theorem positive : (Y.refresh s.now).Positive := by
  rintro p ⟨g,hg,hp⟩
  exact (s.funded pos _ (Y.B.frame.old g hg)).trans_eq
    ((Y.refresh s.now).payment.live g hg p hp)

theorem opening (track : (Y.refresh s.now).Tracked t) (sub : Y.H ⊆ X.H)
    (a) (bad : X.bits a ≠ X.bits (X.L.mate a)) :
    X.Opening a bad X.H V (Y.refresh s.now) := by
  refine ⟨s.positive pos,track.witnessed,s.faults,s.cap,?_,?_⟩
  · intro g hg p hp zero mem
    exact (pos _ mem).ne' ((V.payment.live g hg p hp).trans zero)
  intro z h _ g hg
  exact .inl (sub (Y.B.frame.old _ hg))

end BatchState
end TriangleFree.Search.Position
