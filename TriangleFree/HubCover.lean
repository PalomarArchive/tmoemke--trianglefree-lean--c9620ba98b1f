-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubPlan

@[expose] public section

/-! The pages on a spine form a family closed under sharing an edge.
A page of the enlarged tree has exactly one tree edge and an exterior
tip, or exactly two tree edges. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b x u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page}

def Bundle (P : Model G β) (S : Finset (Fin n)) (K : G.Page) : Prop :=
  K ∈ P.T ∧ ∃ e ∈ K.val, e ∈ P.treeEdges S

theorem HubPlan.bundle (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hk : K ∈ P.T) (ek : e ∈ K.val) (he : e ∈ P.treeEdges T) : P.Bundle S K := by
  by_cases old : e ∈ P.treeEdges S
  · exact ⟨hk,e,ek,old⟩
  obtain ⟨h,hh,L,hl,el,mem⟩ := (R.kept l ev he).2.1
  rw [R.trimmed] at he
  have privateEdge := (R.core.new_edge l he old).2.1
  have eq : K = L := by
    by_contra ne
    exact privateEdge ⟨K,hk,L,hl,ne,ek,el⟩
  exact eq.symm ▸ (show P.Bundle S L from ⟨hl,h,mem,hh⟩)

theorem Bundle.closed (c : P.Bundle S K) (s : P.Spine S) (l : P.Laws)
    (hl : L ∈ P.T) (ek : e ∈ K.val) (el : e ∈ L.val) : P.Bundle S L := by
  by_cases eq : K = L
  · exact eq ▸ c
  obtain ⟨hk,h,mem,hh⟩ := c
  have sh : P.Shared e := ⟨K,hk,L,hl,eq,ek,el⟩
  have good := P.strong_eligible (sh.strong l)
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp hh
  obtain ⟨w,f,g,hf,hg,val⟩ := (G.links_edge h).spokes K mem
  refine ⟨hl,e,el,?_⟩
  simp only [val,mem_insert,mem_singleton] at ek
  rcases ek with rfl|rfl|rfl
  · exact hh
  · exact edge_inside hf good hu (s.closed _ _ _ hf sh hu)
  · exact edge_inside hg good hv (s.closed _ _ _ hg sh hv)

theorem HubPlan.classify (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K x u v e f g) (hk : K ∈ P.T) (he : e ∈ P.treeEdges T) :
    (x ∉ T ∧ e ∈ P.treeEdges S) ∨ (f ∈ P.treeEdges T ∧ g ∉ P.treeEdges T) ∨
      (g ∈ P.treeEdges T ∧ f ∉ P.treeEdges T) := by
  have good := (mem_treeEdges.mp he).1
  by_cases tf : f ∈ P.treeEdges T
  · refine .inr (.inl ⟨tf,fun tg => ?_⟩)
    exact l.no_triangle ⟨e,H.E,good⟩ ⟨g,H.H.symm,(mem_treeEdges.mp tg).1⟩
      ⟨f,H.F.symm,(mem_treeEdges.mp tf).1⟩
  by_cases tg : g ∈ P.treeEdges T
  · exact .inr (.inr ⟨tg,tf⟩)
  obtain ⟨hu,hv⟩ := (link_treeEdges H.E good).mp he
  left
  constructor
  · intro hx
    exact l.leaf_outside H.E H.H.symm H.F.symm hk H.turn.mem H.swap.mem good
      (fun h => tg (edge_inside H.H h hx hu))
      (fun h => tf (edge_inside H.F h hx hv)) (R.tree.connected hu hx)
  · obtain ⟨_,h,mem,hh⟩ := R.bundle l ev hk H.mem he
    have inT : h ∈ P.treeEdges T := by
      obtain ⟨gh,hi,hj⟩ := mem_treeEdges.mp hh
      exact mem_treeEdges.mpr ⟨gh,R.sub hi,R.sub hj⟩
    simp only [H.eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact hh
    · exact (tf inT).elim
    · exact (tg inT).elim

end TriangleFree.Forest.Model
