-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldChain

@[expose] public section

namespace TriangleFree.Graph
open Query Forest Stage Wiring Finset
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}
    {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}

theorem PricedForest.removed_of_step (f : G.PricedForest M w T) (hm : G.Feasible M)
    (p : BookPath (atGraph G w T) B r rep)
    (step : ∀ W : G.TurnRule M, Assembly.StepCheck W) : G.Removed M w T := by
  obtain ⟨D,Z,L,h⟩ := f.wire hm p
  obtain ⟨W,prot,marked⟩ := h.prescribed p hm
  obtain ⟨Y,F,b,ref,part⟩ := marked.fold Function.injective_id (fun _ => rfl) (step W)
  exact ⟨B,r,rep,D,Z,L,Y,F,W,b,p,h,ref,prot,F.of_part part⟩

/-- All interactions between different cuts have been discharged.
Only the single-step condition refers to gates removed at a book. -/
theorem exact_of_step (hm : G.Feasible M) (hk : 3391 ≤ k)
    (step : ∀ W : G.TurnRule M, Assembly.StepCheck W) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) := by
  apply exact_of_removed hm hk
  intro w crit
  obtain ⟨T,ne,ready,f⟩ := crit.forest
  obtain ⟨_,_,_,p⟩ := books_finish (initial G w T) ready
  exact ⟨T,ne,ready,f,fun _ => f.removed_of_step hm p step⟩

end TriangleFree.Graph
