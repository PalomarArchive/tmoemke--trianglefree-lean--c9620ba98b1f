-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubBase

@[expose] public section

/-! Any shared edge extends to a tree of shared edges closed under
shared adjacency. At each extension the induced tree gains just one edge. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {u v : Fin n} {U : Finset (Fin n)} {e : Fin m}

theorem Tree.attach_edges (t : P.Tree U) (l : P.Laws) (hu : u ∈ U)
    (link : G.Links e u v) (g : P.Eligible e) (out : v ∉ U) :
    P.treeEdges (insert v U) = insert e (P.treeEdges U) := by
  have tip : P.Tip (insert v U) v u e := by
    refine ⟨mem_insert_self _ _,mem_insert_of_mem hu,link.symm,g,?_⟩
    intro w hw b
    obtain ⟨_,sub,_,_,_,r⟩ := t w ((mem_insert.mp hw).resolve_left b.ne.symm) u hu
    by_contra ne
    exact out (sub (r.middle l ne b.symm ⟨e,link.symm,g⟩))
  rw [tip.treeEdges_eq,erase_insert out]

theorem Shared.spine (seed : P.Shared e) (l : P.Laws) :
    ∃ S, P.Spine S ∧ e ∈ P.treeEdges S := by
  classical
  let choices := (univ : Finset (Finset (Fin n))).filter fun S =>
    P.Tree S ∧ e ∈ P.treeEdges S ∧ ∀ f ∈ P.treeEdges S, P.Shared f
  have ne : choices.Nonempty := by
    have link := G.links_edge e
    have g := P.strong_eligible (seed.strong l)
    have adj : P.Adj (G.edge e).1 (G.edge e).2 := ⟨e,link,g⟩
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,adj.tree_pair l,?_⟩⟩
    rw [(P.single_tree _).attach_edges l (mem_singleton_self _) link.symm g
      (by simpa using link.ne),P.treeEdges_singleton]
    simp [seed]
  obtain ⟨S,hs,maximal⟩ := choices.exists_max_image Finset.card ne
  obtain ⟨tree,he,all⟩ := (mem_filter.mp hs).2
  obtain ⟨_,h₁,h₂⟩ := mem_treeEdges.mp he
  refine ⟨S,⟨tree,one_lt_card.mpr ⟨_,h₁,_,h₂,(G.links_edge e).ne⟩,all,?_⟩,he⟩
  intro f u v link shared hu
  by_contra out
  have g := P.strong_eligible (shared.strong l)
  have bigger : insert v S ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _,tree.attach l hu ⟨f,link.symm,g⟩,?_⟩
    rw [tree.attach_edges l hu link g out]
    refine ⟨mem_insert_of_mem he,fun d hd => ?_⟩
    rcases mem_insert.mp hd with rfl|hd
    · exact shared
    · exact all d hd
  have le := maximal _ bigger
  rw [card_insert_of_notMem out] at le
  omega

end TriangleFree.Forest.Model
