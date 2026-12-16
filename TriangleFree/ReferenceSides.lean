-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReferenceMove
public import TriangleFree.ReferenceChord
public import TriangleFree.ReferenceTight
public import TriangleFree.ReferenceLeaf
public import TriangleFree.ReferenceSquare

@[expose] public section

/-! A missing base cannot support an unpaired leaf spoke in an optimum.
A routed chord or a complete leaf would force a square. All remaining
spokes would have to be on the same side, allowing a strict gain. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {x : Word m × β}

theorem HubPlan.fan_subset (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (off : x.1 e = false) (link : G.Links e u v) :
    P.fan T x.1 e v ⊆ P.fan T x.1 e u := by
  intro K kv
  obtain ⟨hk,w,out,f,g,H⟩ := fan_frame link (mem_union_right _ kv)
  have sf := (H.flip.fan_iff.mp kv).2.2
  by_contra ku
  have mg : x.1 g = false := by
    cases sel : x.1 g
    · rfl
    exact (ku (H.fan_iff.mpr ⟨hk,out,sel⟩)).elim
  obtain ⟨sh,ua,_,cheap⟩ := R.reference_leaf l ev hx px he off H hk out sf mg
  have incomplete {L : G.Page} {i : Fin n} {r s : Fin m} (J : Frame L i u v e r s)
      (hl : L ∈ P.T) (sr : x.1 r = true) (ss : x.1 s = true) : False := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩ := R.reference_square l ev hx px he sh off J hl sr ss
    exact ku (eq.symm ▸ kv)
  have unrouted : P.routed T x.1 e = ∅ := by
    apply eq_empty_of_forall_notMem
    intro L hl
    obtain ⟨_,_,_,J,sr,ss⟩ := R.routed_complete l ev hx px he off link hl
    exact incomplete J (mem_chords.mp (mem_routed.mp hl).1).1 sr ss
  have empty : P.fan T x.1 e u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro L lu
    obtain ⟨hl,_,away,r,_,J⟩ := fan_frame link (mem_union_left _ lu)
    have ss := (J.fan_iff.mp lu).2.2
    cases sr : x.1 r with
    | true => exact incomplete J hl sr ss
    | false =>
      have va := (R.reference_leaf l ev hx px he off J.flip hl away ss sr).2.1
      exact link.ne (ua.trans va.symm)
  obtain ⟨p,U,V,fit,gain⟩ := R.improve_lone l ev (optimal_cap hx) he off unrouted link empty kv cheap
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  have bound := R.reference_upper l ev hx px assign he p U V fit
  rw [R.routed_charge l ev hx px he off assign,unrouted,off] at bound
  simp only [card_empty,Nat.cast_zero,bit,Bool.false_eq_true,↓reduceIte,sub_zero,
    mul_zero,zero_add,sum_empty] at bound
  exact gain.not_ge (sub_nonpos.mp bound)

theorem HubPlan.equal_fans (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (off : x.1 e = false) (link : G.Links e u v) :
    P.fan T x.1 e u = P.fan T x.1 e v :=
  Subset.antisymm (R.fan_subset l ev hx px he off link.symm) (R.fan_subset l ev hx px he off link)

end TriangleFree.Forest.Model
