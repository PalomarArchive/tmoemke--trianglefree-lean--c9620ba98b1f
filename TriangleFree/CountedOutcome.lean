-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedRun

@[expose] public section

namespace TriangleFree
namespace Graph
variable {n m k : ℕ} (G : Graph n m)

/-- The normalized and face-feasibility requests satisfy one joint bound,
including the last iteration if the algorithm detects a fixed point. -/
theorem counted_calls (w : Vec m) (solve : Solver m) (hk : 3391 ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) w (solve X)) :
    let calls := (Counted.optimize solve emptyWord (rounds m)).2
    calls.length ≤ (m+1)*rounds m ∧ ∀ c ∈ calls, c.Legal G.family solve :=
  ⟨Counted.optimize_bound _ _ _, Counted.optimize_legal (G.fixed_valid w solve hk lp)
    ((G.mem_family _).mpr G.empty_feasible) _⟩

theorem counted_matching (w : Vec m) (solve : Solver m) (hk : 3391 ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) w (solve X)) :
    Best G.family w (Counted.optimize solve emptyWord (rounds m)).1 := by
  rw [Counted.optimize_eq]
  exact G.fixed_matching w solve hk lp

theorem counted_factor (w : Vec m) (solve : Solver m) (hk : 3391 ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) (G.factorWeights w) (solve X)) :
    let X := (Counted.optimize solve emptyWord (rounds m)).1
    (G.Factor X ∧ ∀ N, G.Factor N → value w N ≤ value w X) ∨ ¬ ∃ N, G.Factor N := by
  rw [Counted.optimize_eq]
  exact G.fixed_factor w solve hk lp

end Graph
end TriangleFree
