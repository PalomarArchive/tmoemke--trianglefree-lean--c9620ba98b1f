-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RebateRoute

@[expose] public section

/-! The distance formula for an arbitrary assignment of vertex prices.
Each internal vertex contributes twice in the sum of edge lengths. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type}

noncomputable def adjustedLength (P : Model G β) (t : Fin n → ℚ) (e : Fin m) : ℚ :=
  2 * P.w e - t (G.edge e).1 - t (G.edge e).2

variable [Fintype β] {P : Model G β} {i j : Fin n} {V : Finset (Fin n)} {W B L : ℚ}

theorem Route.isTree (r : P.Route i j V W B L) (l : P.Laws) : P.Tree V := by
  refine (P.tree_iff V).mpr ?_
  intro a ha b hb
  obtain ⟨_,sub,_,_,_,left⟩ := r.suffix_inside (Subset.rfl : V ⊆ V) ha
  obtain ⟨_,sub',_,_,_,right⟩ := r.suffix_inside (Subset.rfl : V ⊆ V) hb
  exact .trans _ j _ (left.within sub) ((right.reverse l).within sub')

theorem Route.adjusted_distance (r : P.Route i j V W B L) (l : P.Laws) (t : Fin n → ℚ) :
    (t i + t j - ∑ e ∈ P.treeEdges V, P.adjustedLength t e) / 2 =
      (∑ v ∈ V, t v) - W := by
  induction r with
  | point i =>
    rw [P.treeEdges_singleton i,sum_empty,sum_singleton]
    ring
  | @step i p j U W B L e h g out tail ih =>
    have leaf := tail.head_tip l h g out
    have length : P.adjustedLength t e = 2 * P.w e - t i - t p := by
      unfold adjustedLength
      rcases h with h|h
      · rw [h]
      · rw [h]
        simp only
        ring
    rw [leaf.treeEdges_eq,sum_insert leaf.edge_out,erase_insert out,sum_insert out,length]
    linarith only [ih]

end TriangleFree.Forest.Model
