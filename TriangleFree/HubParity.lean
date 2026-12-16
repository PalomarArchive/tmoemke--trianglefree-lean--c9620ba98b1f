-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubPlan

@[expose] public section

/-! Any nonempty odd edge support has a vertex with exactly one incident
odd edge. Thus parity at every hub forces parity on every tree edge,
without a connectivity hypothesis on the selected vertices. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β] {P : Model G β}

theorem Laws.edge_parity (l : P.Laws) {T : Finset (Fin n)} (D : Fin m → ℕ)
    (even : ∀ i, Even (∑ e ∈ P.treeEdges T,
      if (G.edge e).1 = i ∨ (G.edge e).2 = i then D e else 0)) :
    ∀ e ∈ P.treeEdges T, Even (D e) := by
  classical
  intro d hd
  by_contra odd
  let S := univ.filter fun i => ∃ j e, e ∈ P.treeEdges T ∧ ¬ Even (D e) ∧ G.Links e i j
  have node : ∀ {i j e}, e ∈ P.treeEdges T → ¬ Even (D e) → G.Links e i j → i ∈ S :=
    fun {_ j e} he hn h => mem_filter.mpr ⟨mem_univ _,j,e,he,hn,h⟩
  obtain ⟨i,hi,leaf⟩ := l.forest S ⟨_,node hd odd (G.links_edge d)⟩
  obtain ⟨j,e,he,hn,h⟩ := (mem_filter.mp hi).2
  let w (f : Fin m) := if (G.edge f).1 = i ∨ (G.edge f).2 = i then D f else 0
  have at_i : w e = D e := by
    rcases h with eq|eq <;> simp [w,eq]
  have rest (f : Fin m) (hf : f ∈ (P.treeEdges T).erase e) : Even (w f) := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hf
    unfold w
    split
    · rename_i incident
      by_contra of'
      obtain ⟨k,g⟩ : ∃ k, G.Links f i k := by
        rcases incident with eq|eq
        · rw [← eq]; exact ⟨_,G.links_edge f⟩
        · rw [← eq]; exact ⟨_,(G.links_edge f).symm⟩
      have kj := leaf k (node mem of' g.symm) j (node he hn h.symm)
        ⟨f,g.symm,(mem_treeEdges.mp mem).1⟩ ⟨e,h.symm,(mem_treeEdges.mp he).1⟩
      subst k
      exact ne (g.unique h)
    · exact ⟨0,rfl⟩
  have total (F : Finset (Fin m)) (all : ∀ f ∈ F, Even (w f)) : Even (∑ f ∈ F, w f) := by
    induction F using Finset.induction_on with
    | empty => rw [sum_empty]; exact ⟨0,rfl⟩
    | @insert f F out ih =>
      rw [sum_insert out,Nat.even_add]
      exact iff_of_true (all f (mem_insert_self _ _)) (ih fun g hg => all g (mem_insert_of_mem hg))
  have both : Even (∑ f ∈ P.treeEdges T, w f) := even i
  rw [← add_sum_erase _ _ he,at_i,Nat.even_add] at both
  exact hn (both.mpr (total _ rest))

end TriangleFree.Forest.Model
