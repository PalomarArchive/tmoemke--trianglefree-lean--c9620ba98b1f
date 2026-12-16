-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubBase

@[expose] public section

/-! On a spine all eligible edges are shared. Select the unique positive
rebate if present. Every spine edge survives the adjusted budget test. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S : Finset (Fin n)} {d e : Fin m}

theorem Spine.prices (s : P.Spine S) (l : P.Laws) :
    ∃ a b d, a ∈ S ∧ b ∈ S ∧ G.Links d b a ∧ P.Strong d ∧
      (∀ e ∈ P.treeEdges S, ¬ G.Links e a b → P.rebate (G.edge e).1 (G.edge e).2 = 0) := by
  have pick : ∃ d ∈ P.treeEdges S, ∀ e ∈ P.treeEdges S,
      0 < P.rebate (G.edge e).1 (G.edge e).2 → e = d := by
    by_cases pos : ∃ d ∈ P.treeEdges S, 0 < P.rebate (G.edge d).1 (G.edge d).2
    · obtain ⟨d,hd,rd⟩ := pos
      refine ⟨d,hd,fun e he re => ?_⟩
      have reach := s.tree.connected (mem_treeEdges.mp he).2.1 (mem_treeEdges.mp hd).2.1
      exact l.unique_rebate (G.links_edge e) (G.links_edge d)
        ((s.all e he).strong l) ((s.all d hd).strong l) reach re rd
    · obtain ⟨u,hu⟩ := card_pos.mp (lt_trans Nat.zero_lt_one s.big)
      obtain ⟨v,hv,d,link,good⟩ := s.tree.neighbor hu s.big
      exact ⟨d,edge_inside link good hu hv,fun e he re => (pos ⟨e,he,re⟩).elim⟩
  obtain ⟨d,hd,unique⟩ := pick
  obtain ⟨_,hb,ha⟩ := mem_treeEdges.mp hd
  refine ⟨_,_,d,ha,hb,G.links_edge d,(s.all _ hd).strong l,fun e he other => ?_⟩
  have nn := P.rebate_nonneg l.exchange l.sharedBound (G.links_edge e) (mem_treeEdges.mp he).1
  refine le_antisymm (le_of_not_gt fun pos => other ?_) nn
  rw [unique e he pos]
  exact (G.links_edge d).symm

theorem Spine.kept (s : P.Spine S) (l : P.Laws) (ev : P.EvenExchange)
    (ha : a ∈ S) (ba : G.Links d b a) (strong : P.Strong d) (he : e ∈ P.treeEdges S) :
    P.Kept S a b e := by
  obtain ⟨K,hk,L,hl,ne,ek,el⟩ := s.all _ he
  have reach := s.tree.connected ha (mem_treeEdges.mp he).2.1
  refine ⟨(mem_treeEdges.mp he).1,⟨e,he,K,hk,ek,ek⟩,fun M hm em => ?_⟩
  by_cases eq : M = K
  · subst M
    exact (l.page_strict ev ba strong reach hk hl ne ek el).le
  · exact (l.page_strict ev ba strong reach hm hk eq em ek).le

end TriangleFree.Forest.Model
