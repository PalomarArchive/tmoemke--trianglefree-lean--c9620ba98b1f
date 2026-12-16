-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardPrivate

@[expose] public section

/-! Decompose any additive quantity on the selected removed edges.
The families of spokes are disjoint between different books, and
between the two sides of one book, even when both spokes are present. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {X : Word m}
    {α : Type} [AddCommMonoid α]

noncomputable def fanEdges (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (e : Fin m) (u : Fin n) : Finset (Fin m) :=
  (P.fan T X e u).image (spokeId e u)

noncomputable def bookSpokes (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (e : Fin m) : Finset (Fin m) :=
  P.fanEdges T X e (G.edge e).1 ∪ P.fanEdges T X e (G.edge e).2

omit [Fintype β] in
theorem mem_bookSpokes :
    g ∈ P.bookSpokes T X e ↔ ∃ u v, G.Links e u v ∧ ∃ K ∈ P.fan T X e u, g = spokeId e u K := by
  simp only [bookSpokes,fanEdges,mem_union,mem_image]
  constructor
  · rintro (⟨K,hk,rfl⟩|⟨K,hk,rfl⟩)
    · exact ⟨_,_,G.links_edge e,K,hk,rfl⟩
    · exact ⟨_,_,(G.links_edge e).symm,K,hk,rfl⟩
  rintro ⟨u,v,h,K,hk,rfl⟩
  rcases h with h|h
  · left
    rw [h]
    exact ⟨K,hk,rfl⟩
  right
  rw [h]
  exact ⟨K,hk,rfl⟩

theorem HubPlan.sum_fanEdges (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) (he : e ∈ P.treeEdges T) (u : Fin n) (c : Fin m → α) :
    (∑ g ∈ P.fanEdges T X e u, c g) = ∑ K ∈ P.fan T X e u, c (spokeId e u K) :=
  sum_image (fun _ hk _ hl eq => (R.spoke_inj l ev he he hk hl eq).2.2)

theorem HubPlan.sum_bookSpokes (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) (c : Fin m → α) :
    (∑ g ∈ (P.treeEdges T).biUnion (P.bookSpokes T X), c g) =
      ∑ e ∈ P.treeEdges T, ((∑ K ∈ P.fan T X e (G.edge e).1, c (spokeId e (G.edge e).1 K)) +
        (∑ K ∈ P.fan T X e (G.edge e).2, c (spokeId e (G.edge e).2 K))) := by
  have diff : (P.treeEdges T : Set (Fin m)).PairwiseDisjoint (P.bookSpokes T X) := by
    intro e he f hf ne
    change Disjoint (P.bookSpokes T X e) (P.bookSpokes T X f)
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨_,_,_,K,hk,eq⟩ := mem_bookSpokes.mp hg
    obtain ⟨_,_,_,L,hl,eq'⟩ := mem_bookSpokes.mp hg'
    exact ne (R.spoke_inj l ev he hf hk hl (eq.symm.trans eq')).1
  rw [sum_biUnion diff]
  apply sum_congr rfl
  intro e he
  have side : Disjoint (P.fanEdges T X e (G.edge e).1) (P.fanEdges T X e (G.edge e).2) := by
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨K,hk,eq⟩ := mem_image.mp hg
    obtain ⟨L,hl,eq'⟩ := mem_image.mp hg'
    exact (G.links_edge e).ne (R.spoke_inj l ev he he hk hl (eq.trans eq'.symm)).2.1
  rw [bookSpokes,sum_union side,R.sum_fanEdges l ev X he,R.sum_fanEdges l ev X he]

theorem HubPlan.removed_sum (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) (c : Fin m → α) :
    (∑ e ∈ (P.removed T).filter (fun e => X e = true), c e) =
      (∑ e ∈ (P.treeEdges T).filter (fun e => X e = true), c e) +
      (∑ K ∈ P.chords T X, c (P.chordOf T K)) +
      (∑ e ∈ P.treeEdges T, ((∑ K ∈ P.fan T X e (G.edge e).1, c (spokeId e (G.edge e).1 K)) +
        (∑ K ∈ P.fan T X e (G.edge e).2, c (spokeId e (G.edge e).2 K)))) := by
  let A := (P.treeEdges T).filter (fun e => X e = true)
  let B := (P.chords T X).image (P.chordOf T)
  let C := (P.treeEdges T).biUnion (P.bookSpokes T X)
  have cover : (P.removed T).filter (fun e => X e = true) = (A ∪ B) ∪ C := by
    ext g
    simp only [A,B,C,mem_filter,mem_union,mem_image,mem_biUnion,mem_bookSpokes]
    constructor
    · rintro ⟨hg,sel⟩
      rcases R.removed_cover l ev hg sel with tree|⟨K,hk,eq⟩|spoke
      · exact .inl (.inl ⟨tree,sel⟩)
      · exact .inl (.inr ⟨K,hk,eq.symm⟩)
      · exact .inr spoke
    rintro ((⟨hg,sel⟩|⟨K,hk,rfl⟩)|⟨e,he,_,_,_,K,hk,rfl⟩)
    · exact ⟨mem_removed.mpr (.inl hg),sel⟩
    · exact ⟨P.chord_removed l hk,(P.chordOf_spec l hk).2⟩
    · obtain ⟨rem,sel,_⟩ := P.spoke_removed he hk
      exact ⟨rem,sel⟩
  have ab : Disjoint A B := by
    rw [disjoint_left]
    intro g hg mem
    obtain ⟨K,hk,rfl⟩ := mem_image.mp mem
    exact (P.chordOf_spec l hk).1.not_tree l (mem_filter.mp hg).1
  have abc : Disjoint (A ∪ B) C := by
    rw [disjoint_left]
    intro g mem hg
    obtain ⟨e,he,spoke⟩ := mem_biUnion.mp hg
    obtain ⟨_,_,_,K,hk,rfl⟩ := mem_bookSpokes.mp spoke
    rcases mem_union.mp mem with tree|chord
    · exact (P.spoke_removed he hk).2.2 (mem_filter.mp tree).1
    obtain ⟨L,hl,eq⟩ := mem_image.mp chord
    exact P.chord_ne_spoke l hl hk eq
  have inj : Set.InjOn (P.chordOf T) (P.chords T X) := fun _ hk _ hl => P.chord_inj l hk hl
  rw [cover,sum_union abc,sum_union ab,← R.sum_bookSpokes l ev X c]
  unfold B
  rw [sum_image inj]

end TriangleFree.Forest.Model
