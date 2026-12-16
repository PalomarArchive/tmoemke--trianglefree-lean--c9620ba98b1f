-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AssignCost

@[expose] public section

/-! A connected eligible tree with all weak edges pendant admits one
fixed rebate assignment for every nontrivial connected subtree. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j : Fin n} {T : Finset (Fin n)}

def TrimTree (P : Model G β) (T : Finset (Fin n)) : Prop :=
  P.Tree T ∧ ∃ d ∈ P.treeEdges T, P.Strong d ∧
    ∀ e ∈ P.treeEdges T, ¬ P.Strong e → ∃ k p, P.Tip T k p e

theorem Tree.connected (t : P.Tree T) (hi : i ∈ T) (hj : j ∈ T) :
    Relation.EqvGen P.Adj i j := by
  obtain ⟨_,sub,_,_,_,r⟩ := t i hi j hj
  clear hi hj sub
  induction r with
  | point => exact .refl _
  | step h g _ _ ih => exact .trans _ _ _ (.rel _ _ ⟨_,h,g⟩) ih

theorem TrimTree.prices (t : P.TrimTree T) (l : P.Laws) :
    ∃ a b d own, a ∈ T ∧ b ∈ T ∧ G.Links d b a ∧ P.Strong d ∧ P.Assigns T a b own := by
  classical
  obtain ⟨tree,d₀,hd₀,s₀,tips⟩ := t
  have best : ∃ d ∈ P.treeEdges T, P.Strong d ∧ ∀ e ∈ P.treeEdges T, P.Strong e →
      0 < P.rebate (G.edge e).1 (G.edge e).2 → e = d := by
    by_cases pos : ∃ d ∈ P.treeEdges T, P.Strong d ∧ 0 < P.rebate (G.edge d).1 (G.edge d).2
    · obtain ⟨d,hd,sd,rd⟩ := pos
      refine ⟨d,hd,sd,fun e he se re => ?_⟩
      have reach := tree.connected (mem_treeEdges.mp he).2.1 (mem_treeEdges.mp hd).2.1
      exact l.unique_rebate (G.links_edge e) (G.links_edge d) se sd reach re rd
    · exact ⟨d₀,hd₀,s₀,fun e he se re => (pos ⟨e,he,se,re⟩).elim⟩
  obtain ⟨d,hd,sd,unique⟩ := best
  let a := (G.edge d).2
  let b := (G.edge d).1
  have link : G.Links d b a := G.links_edge d
  have assign : ∀ e, ∃ v, e ∈ P.treeEdges T →
      (¬ G.Links e a b ∧ ∃ p, P.Tip T v p e) ∨ (v = a ∧ G.Links e a b) ∨
      P.rebate (G.edge e).1 (G.edge e).2 = 0 := by
    intro e
    by_cases same : e = d
    · subst e
      exact ⟨a,fun _ => .inr (.inl ⟨rfl,link.symm⟩)⟩
    by_cases he : e ∈ P.treeEdges T
    · by_cases s : P.Strong e
      · have nn := P.rebate_nonneg l.exchange l.sharedBound (G.links_edge e) (P.strong_eligible s)
        have le := le_of_not_gt (fun pos => same (unique e he s pos))
        exact ⟨a,fun _ => .inr (.inr (le_antisymm le nn))⟩
      obtain ⟨k,p,tip⟩ := tips e he s
      exact ⟨k,fun _ => .inl ⟨fun h => same (h.unique link.symm),p,tip⟩⟩
    · exact ⟨a,fun h => (he h).elim⟩
  choose own valid using assign
  obtain ⟨_,hb,ha⟩ := mem_treeEdges.mp hd
  exact ⟨a,b,d,own,ha,hb,link,sd,valid⟩

end TriangleFree.Forest.Model
