-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPrice

@[expose] public section

/-! Summing the deletion identity over any pruning order counts each
eligible edge of the induced tree exactly once. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i p : Fin n} {U : Finset (Fin n)} {e : Fin m}

noncomputable def treeEdges (P : Model G β) (U : Finset (Fin n)) : Finset (Fin m) := by
  classical
  exact univ.filter fun e => P.Eligible e ∧ (G.edge e).1 ∈ U ∧ (G.edge e).2 ∈ U

theorem mem_treeEdges : e ∈ P.treeEdges U ↔
    P.Eligible e ∧ (G.edge e).1 ∈ U ∧ (G.edge e).2 ∈ U := by
  classical
  simp [treeEdges]

theorem Tip.edge_mem (a : P.Tip U i p e) : e ∈ P.treeEdges U := by
  rw [mem_treeEdges]
  rcases a.link with h|h <;> simp [h,a.good,a.mem,a.parent]

theorem Tip.edge_out (a : P.Tip U i p e) : e ∉ P.treeEdges (U.erase i) := by
  rw [mem_treeEdges]
  rcases a.link with h|h <;> simp [h]

theorem Tip.treeEdges_eq (a : P.Tip U i p e) :
    P.treeEdges U = insert e (P.treeEdges (U.erase i)) := by
  ext d
  rw [mem_insert]
  constructor
  · intro hd
    obtain ⟨good,hu,hv⟩ := mem_treeEdges.mp hd
    have link := links_edge G d
    by_cases h : (G.edge d).1 = i
    · rw [h] at link
      rw [a.only _ hv ⟨d,link,good⟩] at link
      exact .inl (link.unique a.link)
    by_cases g : (G.edge d).2 = i
    · rw [g] at link
      rw [a.only _ hu ⟨d,link.symm,good⟩] at link
      exact .inl (link.symm.unique a.link)
    exact .inr (mem_treeEdges.mpr ⟨good,mem_erase.mpr ⟨h,hu⟩,mem_erase.mpr ⟨g,hv⟩⟩)
  · rintro (rfl | hd)
    · exact a.edge_mem
    obtain ⟨good,hu,hv⟩ := mem_treeEdges.mp hd
    exact mem_treeEdges.mpr ⟨good,mem_of_mem_erase hu,mem_of_mem_erase hv⟩

theorem Tree.loss_of_settled (t : P.Tree U) (l : P.Laws)
    (settled : ∀ V, P.Tree V → P.Settled V) :
    P.loss U = (∑ i ∈ U, P.z i) -
      ∑ e ∈ P.treeEdges U, P.rebate (G.edge e).1 (G.edge e).2 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases big : 1 < U.card
    · obtain ⟨i,p,e,a⟩ := t.tip l big
      have price := (settled U t).price i p e a
      have rec' := ih _ (erase_ssubset a.mem) (t.prune a)
      have eq : P.rebate (G.edge e).1 (G.edge e).2 = P.rebate i p := by
        rcases a.link with h|h
        · rw [h]
        · simpa only [h] using P.rebate_symm p i
      rw [a.treeEdges_eq,sum_insert a.edge_out,eq,← add_sum_erase _ P.z a.mem]
      unfold fee at price
      unfold loss at rec' ⊢
      linarith only [rec',price]
    have none : P.treeEdges U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
      exact (links_edge G e).ne (card_le_one_iff.mp (le_of_not_gt big) hu hv)
    rw [none,sum_empty,sub_zero]
    rcases U.eq_empty_or_nonempty with h|⟨v,hv⟩
    · simp [h,loss]
    · have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simpa using le_of_not_gt big)
      rw [← eq,sum_singleton,z]

end TriangleFree.Forest.Model
