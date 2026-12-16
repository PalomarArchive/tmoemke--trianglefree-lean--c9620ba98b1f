-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookStage

@[expose] public section

/-! A selected tree edge contributes its half budget in addition to
half the sum of its hub prices. Routing a selected chord removes the two half
budgets and leaves exactly one adjusted page charge. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b w u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K : G.Page}

theorem HubPlan.tree_weight (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : G.Links e u v) (he : e ∈ P.treeEdges T) :
    P.w e = (P.assigned T own u + P.assigned T own v + P.budget a b e) / 2 := by
  rw [← R.owner.length l ev R.ab (R.sub R.first) (R.sub R.second) he,adjustedLength]
  rcases H with h|h <;> rw [h] <;> ring

theorem HubPlan.chord_weight (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (hf : f ∈ P.treeEdges T)
    (hg : g ∈ P.treeEdges T) :
    P.w e = (P.assigned T own u + P.assigned T own v - P.budget a b f -
      P.budget a b g) / 2 + P.pagePrice a b K := by
  have eq := R.owner.centered l ev R.ab (R.sub R.first) (R.sub R.second) H.swap hk hf hg
  linarith only [eq,R.tree_weight l ev H.F hf,R.tree_weight l ev H.H hg]

end TriangleFree.Forest.Model
