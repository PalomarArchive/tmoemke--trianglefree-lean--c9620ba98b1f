-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPriceSum
public import TriangleFree.BranchMiddle

@[expose] public section

/-! Any extra eligible edge at the head of a route would give a common
neighbor omitted by a prefix. Removing that head therefore deletes
exactly its first edge from the induced edge set. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j p v : Fin n} {U : Finset (Fin n)} {W B L : ℚ} {e : Fin m}

theorem Route.prefix_to (r : P.Route p j U W B L) (hv : v ∈ U) :
    ∃ V ⊆ U, ∃ W B L, P.Route p v V W B L := by
  induction r with
  | point p =>
    obtain rfl := mem_singleton.mp hv
    exact ⟨_,Subset.rfl,_,_,_,.point _⟩
  | @step p k j U _ _ _ f h g out _ ih =>
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨_,singleton_subset_iff.mpr (mem_insert_self _ _),_,_,_,.point _⟩
    obtain ⟨V,sub,_,_,_,t⟩ := ih hv
    exact ⟨_,insert_subset_insert p sub,_,_,_,.step h g (fun u => out (sub u)) t⟩

theorem Route.head_tip (r : P.Route p j U W B L) (l : P.Laws) (h : G.Links e i p)
    (g : P.Eligible e) (out : i ∉ U) : P.Tip (insert i U) i p e := by
  refine ⟨mem_insert_self _ _,mem_insert_of_mem r.first,h,g,?_⟩
  intro v hv a
  obtain ⟨V,sub,_,_,_,t⟩ := r.prefix_to ((mem_insert.mp hv).resolve_left a.ne.symm)
  by_contra ne
  exact out (sub (t.middle l (Ne.symm ne) ⟨e,h.symm,g⟩ a))

theorem treeEdges_singleton (P : Model G β) (i : Fin n) : P.treeEdges {i} = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  exact (links_edge G e).ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)

theorem Route.edges (r : P.Route i j U W B L) (l : P.Laws) :
    (∑ e ∈ P.treeEdges U, P.w e) = W ∧
    (∑ e ∈ P.treeEdges U, P.rebate (G.edge e).1 (G.edge e).2) = B := by
  induction r with
  | point i =>
    have none := P.treeEdges_singleton i
    simp [none]
  | @step i p j U _ _ _ e h g out t ih =>
    have a := t.head_tip l h g out
    have eq : P.rebate (G.edge e).1 (G.edge e).2 = P.rebate i p := by
      rcases h with h|h
      · rw [h]
      · simpa only [h] using P.rebate_symm p i
    rw [a.treeEdges_eq,sum_insert a.edge_out,sum_insert a.edge_out,erase_insert out,
      ih.1,ih.2,eq]
    exact ⟨rfl,rfl⟩

end TriangleFree.Forest.Model
