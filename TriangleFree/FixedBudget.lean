-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldComplete

@[expose] public section

/-! L66. The same absolute number of questions works for every finite
simple graph and every feasible incumbent. There is no restriction
on how the forbidden triangles intersect. -/
namespace TriangleFree.Graph
open Forest Stage
variable {n m k : ℕ} (G : Graph n m) {M : Word m}

/-- Exactness on the original edge coordinates, both before and after
the degree-profile refinement. -/
theorem fixed_budget (hm : G.Feasible M) (hk : 3391 ≤ k) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) :=
  exact_of_step hm hk (Assembly.books_checked hm)

theorem fixed_valid (w : Vec m) (solve : Solver m) (hk : 3391 ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) w (solve X)) :
    Valid G.family w solve := by
  intro X hx
  exact ⟨_,(G.fixed_budget ((G.mem_family X).mp hx) hk).1,lp X hx⟩

/-- At most rounds m normalized queries suffice. Every improving
answer needs at most one further feasibility query per original edge. -/
theorem fixed_matching (w : Vec m) (solve : Solver m) (hk : 3391 ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) w (solve X)) :
    Best G.family w (optimize solve emptyWord (rounds m)) := by
  rw [optimize_eq]
  exact run_uniform (G.fixed_valid w solve hk lp) ((G.mem_family _).mpr G.empty_feasible)

theorem fixed_factor (w : Vec m) (solve : Solver m) (hk : 3391 ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) (G.factorWeights w) (solve X)) :
    let X := optimize solve emptyWord (rounds m)
    (G.Factor X ∧ ∀ N, G.Factor N → value w N ≤ value w X) ∨ ¬ ∃ N, G.Factor N :=
  G.best_factor_or_infeasible (G.fixed_matching _ solve hk lp)

end TriangleFree.Graph
