-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightHybrid
public import TriangleFree.SpanEnvelope

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

variable {agree : TipTest n m}

omit [Fintype β] in
theorem envelope_side (link : G.Links f w u) (sub : ∀ i, X i = true → tint M N i = true) :
    (P.envelope f).filter (fun i => AtSite G i w ∧ X i = true) ⊆
      insert f ((P.sidePages M N f w).image (spokeId f w)) := by
  intro i hi
  obtain ⟨env,site,on⟩ := mem_filter.mp hi
  by_cases if' : i = f
  · exact mem_insert.mpr (.inl if')
  obtain ⟨K,hk,fk,ik⟩ := (mem_envelope.mp env).resolve_left if'
  obtain ⟨j,g,H⟩ := lit_frame link fk
  have eq := page_mate fk H.turn.mem ik (at_link link) (at_link H.H.symm) site
    (H.E.apart H.H.symm H.F.ne.symm) (Ne.symm if')
  have pos := H.spoke_id.trans eq
  refine mem_insert_of_mem (mem_image.mpr ⟨K,mem_filter.mpr ⟨hk,fk,?_⟩,pos⟩)
  rw [pos]
  exact sub i on

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
include R l ev

theorem HubPlan.red_envelope (hm : ∀ i, G.degree M i ≤ 2) (hn : ∀ i, G.degree N i ≤ 2)
    (send : P.RedSend T M N agree e f K) (H : Frame K w u v c e f)
    (sub : ∀ i, X i = true → tint M N i = true) :
    ((P.envelope f).filter (fun i => AtSite G i w ∧ X i = true)).card ≤ 2 := by
  obtain ⟨_,he,hf,_,_,on,_,w',u',v',_,F,_,mark,_⟩ := send
  have eq : w = w' := by
    rcases H.F.cases_ends F.F with ⟨eq,_⟩|⟨eq,_⟩
    · exact eq
    rcases H.H.cases_ends F.H with ⟨same,_⟩|⟨same,_⟩
    · exact same
    exact (F.E.ne (same.symm.trans eq)).elim
  subst w'
  have small := R.side_small l ev hm hn he hf (H.F.apart H.H H.E.ne.symm) H.H on mark
  refine (card_le_card (envelope_side H.H sub)).trans ?_
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans small) 1)

theorem HubPlan.dry_room (he : e ∈ P.treeEdges T) (hn : ∀ i, G.degree N i ≤ 2)
    (off : M e = false) (dry : P.Dry T M e)
    (sub : ∀ i, X i = true → tint M N i = true) : P.Room T e X := by
  have edge : (X e).toNat ≤ (N e).toNat := by
    cases sel : X e
    · exact Nat.zero_le _
    have on := (Bool.or_eq_true_iff.mp (sub e sel)).resolve_left (Bool.eq_false_iff.mp off)
    rw [on]
  have fans (i j) (link : G.Links e i j) :=
    card_le_card (dry.fan_sub sub link)
  have link := G.links_edge e
  have left := fans _ _ link
  have right := fans _ _ link.symm
  refine ⟨(Nat.add_le_add left edge).trans (R.fan_cap l ev hn he link),
    (Nat.add_le_add right edge).trans (R.fan_cap l ev hn he link.symm),?_⟩
  intro pos
  obtain ⟨K,hk⟩ := card_pos.mp pos
  have new : N (P.chordOf T K) = true := by
    refine (Bool.or_eq_true_iff.mp (sub _ (P.chordOf_spec l (mem_routed.mp hk).1).2)).resolve_left ?_
    intro old
    have bad := routed_on l hk old
    rw [dry.1] at bad
    exact notMem_empty K bad
  exact (R.routed_room l ev hn he link (card_pos.mpr ⟨K,routed_on l hk new⟩)).imp
    left.trans right.trans

end TriangleFree.Forest.Model
