-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkSender

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {agree : TipTest n m}

theorem HubPlan.dark_outgoing (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0) :
    P.Outgoing T x.1 N (P.darkChoice T x.1 N) e (P.exports (P.RedSend T x.1 N agree) e)
      (P.exports (P.BlueSend T x.1 N agree) e) (P.coedge T e) := by
  constructor
  · intro K h
    obtain ⟨_,f,send⟩ := mem_filter.mp h
    refine ⟨send.routed.2,?_⟩
    obtain ⟨_,he,hf,_,_,old,new,w,u,v,c,H,_⟩ := send
    simp [H.coedge l he hf,old,new]
  intro K h
  obtain ⟨_,f,send⟩ := mem_filter.mp h
  have ch := (mem_routed.mp send.routed.2).1
  obtain ⟨hk,he,hf,miss,off,_,on,_,w,u,v,c,H,cold,_⟩ := send
  have dark := R.dark_invisible l ev hx px ch (by
    intro vis
    have := vis _ H.swap.mem
    simp [tint,miss,off] at this)
  have old : x.1 (P.chordOf T K) = false := by
    rwa [(P.chordOf_spec l ch).1.unique l ⟨w,u,v,e,f,H,he,hf⟩]
  refine ⟨mem_charged.mpr ⟨ch,?_⟩,old⟩
  have mem := dark.2.1
  simp only [H.eq,mem_insert,mem_singleton] at mem
  rcases mem with eq|eq|eq
  · exact ((show P.ChordAt T K c from ⟨_,_,_,_,_,H,he,hf⟩).not_tree l (eq ▸ dark.1)).elim
  · exact eq
  have bad := dark.2.2.2.1
  rw [eq,on] at bad
  contradiction

theorem LocalRoom.overload (localRoom : P.LocalRoom T e X) (over : P.Overloaded T e X)
    {c : Fin m} (H : Frame K w u v c e f) (hk : K ∈ P.T)
    (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T)
    (on : X c = true) :
    2 ≤ (P.fan T X e w).card ∧ X f = false := by
  obtain ⟨_,hu,_⟩ := H.inside he hf
  have cap := localRoom K hk H.swap.mem c H.mem v w u H.F.symm H.E.symm hu on
  have big : 2 ≤ (P.fan T X e w).card := by
    by_contra! h
    apply over.2
    intro y z hy
    rcases H.F.cases_ends hy with ⟨rfl,_⟩|⟨_,rfl⟩
    · omega
    exact cap
  refine ⟨big,?_⟩
  cases sel : X f
  · rfl
  have small := localRoom K hk H.swap.mem f H.turn.mem w v u H.F H.H hu sel
  omega

end TriangleFree.Forest.Model
