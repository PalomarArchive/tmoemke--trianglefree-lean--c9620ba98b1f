-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardFrame
public import TriangleFree.ForwardSum

@[expose] public section

/-! The selected removed edges are indexed without repetition by the
selected tree edges, the centered pages with a selected chord, and the
leaf spokes indexed by their base edge, incident hub and page. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

theorem ChordAt.hubs (ch : P.ChordAt T K e) : (G.edge e).1 ∈ T ∧ (G.edge e).2 ∈ T := by
  obtain ⟨_,_,_,_,_,H,hf,hg⟩ := ch
  obtain ⟨_,hu,hv⟩ := H.inside hf hg
  rcases H.E with h|h <;> simp [h,hu,hv]

theorem chord_inj (P : Model G β) (l : P.Laws) (hk : K ∈ P.chords T X) (hl : L ∈ P.chords T X)
    (eq : P.chordOf T K = P.chordOf T L) : K = L := by
  by_contra ne
  have ch := (P.chordOf_spec l hk).1
  have sh : P.Shared (P.chordOf T K) :=
    ⟨K,(mem_chords.mp hk).1,L,(mem_chords.mp hl).1,ne,ch.mem,
      by rw [eq]; exact (P.chordOf_spec l hl).1.mem⟩
  exact ch.not_tree l (mem_treeEdges.mpr ⟨P.strong_eligible (sh.strong l),ch.hubs⟩)

theorem chord_removed (P : Model G β) (l : P.Laws) (hk : K ∈ P.chords T X) :
    P.chordOf T K ∈ P.removed T := by
  obtain ⟨_,_,_,f,_,H,hf,_⟩ := (P.chordOf_spec l hk).1
  exact mem_removed.mpr (.inr ⟨K,⟨(mem_chords.mp hk).1,f,H.swap.mem,hf⟩,H.mem⟩)

theorem chord_ne_spoke (P : Model G β) (l : P.Laws) (hk : K ∈ P.chords T X)
    (fan : L ∈ P.fan T X e u) : P.chordOf T K ≠ spokeId e u L := by
  obtain ⟨_,_,out,_,_,_,H,_⟩ := mem_fan.mp fan
  have both := (P.chordOf_spec l hk).1.hubs
  rw [H.spoke_id]
  intro eq
  rw [eq] at both
  rcases H.H with h|h
  · rw [h] at both
    exact out both.1
  rw [h] at both
  exact out both.2

theorem spoke_removed (P : Model G β) (he : e ∈ P.treeEdges T) (fan : L ∈ P.fan T X e u) :
    spokeId e u L ∈ P.removed T ∧ X (spokeId e u L) = true ∧ spokeId e u L ∉ P.treeEdges T := by
  obtain ⟨hl,_,out,_,_,_,H,sel⟩ := mem_fan.mp fan
  rw [H.spoke_id]
  refine ⟨mem_removed.mpr (.inr ⟨L,⟨hl,e,H.mem,he⟩,H.turn.mem⟩),sel,?_⟩
  intro hg
  exact out (((link_treeEdges H.H (mem_treeEdges.mp hg).1).mp hg).1)

theorem HubPlan.spoke_inj (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T)
    (hk : K ∈ P.fan T X e u) (hl : L ∈ P.fan T X f v)
    (eq : spokeId e u K = spokeId f v L) : e = f ∧ u = v ∧ K = L := by
  obtain ⟨sk,x,out,_,_,i,H,_⟩ := mem_fan.mp hk
  obtain ⟨sl,y,_,_,_,j,J,_⟩ := mem_fan.mp hl
  rw [H.spoke_id,J.spoke_id] at eq
  subst j
  obtain rfl := R.private_spoke l ev H sk he out L sl J.turn.mem
  have hv := ((link_treeEdges J.E (mem_treeEdges.mp hf).1).mp hf).1
  have uv : u = v := by
    rcases H.H.cases_ends J.H with ⟨_,same⟩|⟨bad,_⟩
    · exact same
    · exact (out (bad.symm ▸ hv)).elim
  have mem := J.mem
  simp only [H.eq,mem_insert,mem_singleton] at mem
  refine ⟨?_,uv,rfl⟩
  rcases mem with h|rfl|rfl
  · exact h.symm
  · exact (out (((link_treeEdges H.F (mem_treeEdges.mp hf).1).mp hf).1)).elim
  · exact (out (((link_treeEdges H.H (mem_treeEdges.mp hf).1).mp hf).1)).elim

theorem ChordAt.selected (ch : P.ChordAt T K e) (l : P.Laws) (hk : K ∈ P.T)
    (sel : X e = true) : ∃ K ∈ P.chords T X, e = P.chordOf T K := by
  have mem : K ∈ P.chords T X := by
    obtain ⟨w,u,v,f,g,H,hf,hg⟩ := ch
    exact mem_chords.mpr ⟨hk,w,u,v,e,f,g,H,hf,hg,sel⟩
  exact ⟨K,mem,ch.unique l (P.chordOf_spec l mem).1⟩

theorem HubPlan.removed_cover (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.removed T) (sel : X e = true) :
    e ∈ P.treeEdges T ∨ (∃ K ∈ P.chords T X, e = P.chordOf T K) ∨
    ∃ f ∈ P.treeEdges T, ∃ u v, G.Links f u v ∧ ∃ K ∈ P.fan T X f u, e = spokeId f u K := by
  rcases mem_removed.mp he with hi|⟨K,⟨hk,i,ik,hi⟩,ek⟩
  · exact .inl hi
  obtain ⟨w,f,g,hf,hg,eq⟩ := (G.links_edge i).spokes K ik
  have H : Frame K w (G.edge i).1 (G.edge i).2 i g f :=
    ⟨G.links_edge i,hg.symm,hf.symm,by rw [eq,pair_comm f g]⟩
  have cases' := R.classify l ev H hk hi
  simp only [eq,mem_insert,mem_singleton] at ek
  rcases ek with rfl|rfl|rfl
  · exact .inl hi
  · rcases cases' with ⟨out,_⟩|⟨tree,_⟩|⟨tree,_⟩
    · exact .inr (.inr ⟨_,hi,_,_,H.E,K,H.fan_iff.mpr ⟨hk,out,sel⟩,H.spoke_id.symm⟩)
    · have ch : P.ChordAt T K _ := ⟨_,_,_,_,_,H.turn,hi,tree⟩
      exact .inr (.inl (ch.selected l hk sel))
    · exact .inl tree
  · rcases cases' with ⟨out,_⟩|⟨tree,_⟩|⟨tree,_⟩
    · exact .inr (.inr ⟨_,hi,_,_,H.flip.E,K,H.flip.fan_iff.mpr ⟨hk,out,sel⟩,H.flip.spoke_id.symm⟩)
    · exact .inl tree
    · have ch : P.ChordAt T K _ := ⟨_,_,_,_,_,H.swap,hi,tree⟩
      exact .inr (.inl (ch.selected l hk sel))

end TriangleFree.Forest.Model
