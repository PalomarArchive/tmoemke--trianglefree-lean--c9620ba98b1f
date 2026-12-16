-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchTheorem
public import TriangleFree.OccupyStage

@[expose] public section

/-! The subtree theorem at the initial graph and after any sequence
of encoded gate additions. No additional exchange premise is needed. -/
namespace TriangleFree.Forest
open Graph Finset
variable {n m k : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {A : Stage n} {U : Finset (Fin n)}

theorem Model.Ready.encoded_subtree (h : P.Ready) (p : Tag.Encoding P.O k)
    (t : P.Tree U) : P.SubtreeBound U := by
  obtain ⟨l,ev,_⟩ := h.encoded_laws p
  exact t.subtree l ev

theorem Stage.Valued.subtree (h : A.Valued) (ready : A.model.Ready) (t : A.model.Tree U) :
    A.model.SubtreeBound U := by
  obtain ⟨l,ev,_⟩ := h.rules ready
  exact t.subtree l ev

end TriangleFree.Forest

namespace TriangleFree.Graph
open Forest Finset
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m} {T : Finset G.Page}

theorem PricedForest.subtree (h : G.PricedForest M w T) :
    let P := Model.mk (vacuous n) T w
    ∀ U, P.Tree U → P.SubtreeBound U :=
  fun _ t => t.subtree h.2.2.2.1 (G.initial_exchange T w).2.2

theorem Critical.subtrees (h : G.Critical k M w) :
    ∃ T : Finset G.Page, T.Nonempty ∧ G.PricedForest M w T ∧
      ∀ U, (Model.mk (vacuous n) T w).Tree U → (Model.mk (vacuous n) T w).SubtreeBound U := by
  obtain ⟨T,ne,_,f⟩ := h.forest
  exact ⟨T,ne,f,f.subtree⟩

end TriangleFree.Graph
