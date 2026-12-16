-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubPlan

@[expose] public section

/-! Each route contributes even incidence at every vertex once its
two terminals are included, also when they coincide. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {i j : Fin n} {e : Fin m}

def countAt (G : Graph n m) (i : Fin n) (e : Fin m) : ℕ :=
  if (G.edge e).1 = i ∨ (G.edge e).2 = i then 1 else 0

theorem countAt_link (he : G.Links e i j) (v : Fin n) :
    countAt G v e = (if i = v then 1 else 0) + (if j = v then 1 else 0) := by
  by_cases eq : i = v
  · subst v
    have ne := he.ne.symm
    rcases he with h|h <;> simp [countAt,h,ne]
  rcases he with h|h <;> simp [countAt,h,eq]

variable {β : Type} [Fintype β] {P : Model G β} {V : Finset (Fin n)} {W B L : ℚ}

theorem Route.count_at (r : P.Route i j V W B L) (l : P.Laws) (v : Fin n) :
    Even ((∑ e ∈ P.treeEdges V, countAt G v e) +
      (if i = v then 1 else 0) + (if j = v then 1 else 0)) := by
  induction r with
  | point i =>
    rw [P.treeEdges_singleton,sum_empty,zero_add]
    exact ⟨_,rfl⟩
  | @step i p j U _ _ _ e h g out t ih =>
    have a := t.head_tip l h g out
    rw [a.treeEdges_eq,sum_insert a.edge_out,erase_insert out,countAt_link h]
    obtain ⟨k,eq⟩ := ih
    refine ⟨k + (if i = v then 1 else 0),?_⟩
    omega

end TriangleFree.Forest.Model
