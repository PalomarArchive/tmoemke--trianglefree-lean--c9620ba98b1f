-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubBase

@[expose] public section

/-! Every selected attachment outside the shared spine is a leaf of the
enlarged tree. Even two different added vertices have no eligible edge
between them, since that would close a cycle through the spine. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k p v : Fin n} {S : Finset (Fin n)} {e : Fin m}

theorem Spine.insert_hub (s : P.Spine S) (l : P.Laws) (hv : v ∈ P.hubs S a b) :
    P.Tree (insert v S) := by
  rcases (P.hubs_mem S a b v).mp hv with old|⟨u,hu,f,h,g⟩
  · rw [insert_eq_of_mem old]
    exact s.tree
  exact s.tree.attach l hu ⟨f,h,g.1⟩

theorem Spine.hubs_tree (s : P.Spine S) (l : P.Laws) (a b : Fin n) :
    P.Tree (P.hubs S a b) := by
  obtain ⟨u,hu⟩ := card_pos.mp (lt_trans Nat.zero_lt_one s.big)
  have reach : ∀ i ∈ P.hubs S a b, Relation.EqvGen (P.Within (P.hubs S a b)) i u := by
    intro i hi
    have sub := insert_subset_iff.mpr ⟨hi,P.sub_hubs S a b⟩
    obtain ⟨_,sv,_,_,_,r⟩ :=
      s.insert_hub l hi i (mem_insert_self _ _) u (mem_insert_of_mem hu)
    exact r.within (Subset.trans sv sub)
  exact (P.tree_iff _).mpr fun i hi j hj =>
    .trans i u j (reach i hi) (.symm j u (reach j hj))

theorem Spine.leaf (s : P.Spine S) (l : P.Laws) (kp : G.Links e k p) (hp : p ∈ S)
    (out : k ∉ S) (kept : P.Kept S a b e) : P.Tip (P.hubs S a b) k p e := by
  have hk := (P.hubs_mem S a b k).mpr (.inr ⟨p,hp,e,kp,kept⟩)
  refine ⟨hk,P.sub_hubs S a b hp,kp,kept.1,?_⟩
  intro v hv adj
  by_contra ne
  obtain ⟨_,sub,_,_,_,r⟩ :=
    s.insert_hub l hv v (mem_insert_self _ _) p (mem_insert_of_mem hp)
  have inV := r.middle l ne adj.symm ⟨e,kp,kept.1⟩
  exact out ((mem_insert.mp (sub inV)).resolve_left adj.ne)

theorem Spine.new_edge (s : P.Spine S) (l : P.Laws) (he : e ∈ P.treeEdges (P.hubs S a b))
    (out : e ∉ P.treeEdges S) :
    P.Kept S a b e ∧ ¬ P.Shared e ∧ ∃ k p, k ∉ S ∧ p ∈ S ∧ P.Tip (P.hubs S a b) k p e := by
  obtain ⟨eligible,hu,hv⟩ := mem_treeEdges.mp he
  have link := G.links_edge e
  obtain ⟨i,j,h,hi,hj,off⟩ : ∃ i j, G.Links e i j ∧ i ∈ P.hubs S a b ∧
      j ∈ P.hubs S a b ∧ i ∉ S := by
    by_cases h : (G.edge e).1 ∈ S
    · exact ⟨_,_,link.symm,hv,hu,fun mem => out (edge_inside link eligible h mem)⟩
    · exact ⟨_,_,link,hu,hv,h⟩
  obtain ⟨q,hq,f,g,kept⟩ := ((P.hubs_mem S a b i).mp hi).resolve_left off
  have tip := s.leaf l g hq off kept
  have eq := tip.only j hj ⟨e,h,eligible⟩
  subst j
  obtain rfl := h.unique g
  exact ⟨kept,fun sh => off (s.closed _ _ _ h.symm sh hq),i,q,off,hq,tip⟩

end TriangleFree.Forest.Model
