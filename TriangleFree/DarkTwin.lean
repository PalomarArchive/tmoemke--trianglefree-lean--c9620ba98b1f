-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkSquare

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {c : Fin m}

/-- A cold chord cannot supply the activity of either adjacent book. -/
theorem shared_of_cold (l : P.Laws) (ch : P.ChordAt T K c) (hk : K ∈ P.T)
    (ek : e ∈ K.val) (cold : M c = false) (wet : ¬ P.Dry T M e) : P.Shared e := by
  by_contra pr
  have only (L) (hl : L ∈ P.T) (el : e ∈ L.val) : L = K :=
    by_contra fun ne => pr ⟨L,hl,K,hk,ne,el,ek⟩
  apply wet
  constructor
  · apply eq_empty_of_forall_notMem
    intro L h
    obtain ⟨hl,el⟩ := routed_at h
    obtain rfl := only L hl el
    obtain ⟨ch',on⟩ := P.chordOf_spec l (mem_routed.mp h).1
    rw [ch.unique l ch',on] at cold
    contradiction
  intro u v _
  apply eq_empty_of_forall_notMem
  intro L h
  obtain ⟨hl,_,_,_,_,_,J,_⟩ := mem_fan.mp h
  obtain rfl := only L hl J.mem
  have top : L ∈ P.chords T (fun _ => true) := by
    obtain ⟨_,_,_,_,_,H,hf,hg⟩ := ch
    exact mem_chords.mpr ⟨hk,_,_,_,_,_,_,H,hf,hg,rfl⟩
  exact disjoint_left.mp (P.chords_disjoint_fan T (fun _ => true) e u)
    top ((P.fan_mask T e u M L).mp h).1

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

/-- For a new chord at a nonempty absent book, the other partner is
also absent in the reference and its own book is empty. This covers
both invisible assignments and compensation at a blue receiver. -/
theorem HubPlan.other_dry (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (H : Frame K w u v c e f) (hk : K ∈ P.T) (hf : f ∈ P.treeEdges T)
    (miss : x.1 e = false) (cold : x.1 c = false) (wet : ¬ P.Dry T x.1 e) :
    x.1 f = false ∧ P.Dry T x.1 f := by
  have ch : P.ChordAt T K c := ⟨w,u,v,e,f,H,he,hf⟩
  have sh := shared_of_cold l ch hk H.swap.mem cold wet
  have cap := optimal_cap hx
  have twin := R.twin_of_wet l ev he hx px miss sh wet H.F
  have off : x.1 f = false := by
    cases sel : x.1 f
    · rfl
    have old := twin.matching cap ((H.H.paint _).trans sel)
    rw [H.E.symm.paint,cold] at old
    contradiction
  refine ⟨off,?_⟩
  by_contra wet'
  have sh' := shared_of_cold l ch hk H.turn.mem cold wet'
  have twin' := R.twin_of_wet l ev hf hx px off sh' wet' H.H
  exact H.E.ne.symm (twin.unique twin' cap H.F.ne H.H.ne)

end TriangleFree.Forest.Model
