-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkLeaf
public import TriangleFree.MarkPage

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g i j : Fin m} {K L : G.Page} {X Y M N : Word m}

theorem Leaf.only_tree (hk : P.Leaf T M N e K)
    (hi : i ∈ P.treeEdges T) (ki : i ∈ K.val) : i = e := by
  obtain ⟨_,_,_,out,_,_,_,_,H⟩ := hk
  simp only [H.eq,mem_insert,mem_singleton] at ki
  rcases ki with eq|rfl|rfl
  · exact eq
  · exact (out (((link_treeEdges H.F (mem_treeEdges.mp hi).1).mp hi).1)).elim
  exact (out (((link_treeEdges H.H (mem_treeEdges.mp hi).1).mp hi).1)).elim

theorem Leaf.not_chord (hk : P.Leaf T M N e K) (l : P.Laws) (he : e ∈ P.treeEdges T)
    (hs : P.Sight T M N L) (ki : P.chordOf T L ∈ K.val) : False := by
  have chord := (P.chordOf_spec l hs.1).1
  have hubs := chord.hubs
  obtain ⟨_,_,_,out,_,_,_,_,H⟩ := hk
  simp only [H.eq,mem_insert,mem_singleton] at ki
  rcases ki with eq|eq|eq
  · exact chord.not_tree l (eq.symm ▸ he)
  · rw [eq] at hubs
    rcases H.F with h|h <;> rw [h] at hubs
    · exact out hubs.1
    exact out hubs.2
  rw [eq] at hubs
  rcases H.H with h|h <;> rw [h] at hubs
  · exact out hubs.1
  exact out hubs.2

theorem Leaf.gone (hk : P.Leaf T M N e K)
    (he : e ∈ P.treeEdges T) (ki : i ∈ K.val) : i ∈ P.removed T := by
  obtain ⟨mem,_,_,_,_,_,_,_,H⟩ := hk
  exact mem_removed.mpr (.inr ⟨K,⟨mem,e,H.mem,he⟩,ki⟩)

theorem HubPlan.leaf_meet (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (_hf : f ∈ P.treeEdges T)
    (hk : P.Leaf T M N e K) (hl : P.Leaf T M N f L)
    (ki : i ∈ K.val) (li : i ∈ L.val) : e = f := by
  by_cases eq : i = e
  · subst i
    exact hl.only_tree he li
  obtain rfl := R.leaf_private l ev he hk hl.1 ki li eq
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := hk
  exact hl.only_tree he H.mem

end TriangleFree.Forest.Model
