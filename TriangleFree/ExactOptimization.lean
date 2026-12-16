-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BinaryTrace

@[expose] public section

/-! Exact optimization for all finite simple graphs. Only the LP service is
supplied externally. The solver receives bit strings and the graph algorithm
needs neither a priced forest nor a list of feasible words as input. -/
namespace TriangleFree.Graph
open Service
variable {n m k : ℕ} (G : Graph n m) (s : Service) (w : Vec m)

/-- The effective reduction with bounds on both binary transcripts.
Use any fixed k at least 3391, independent of the input. -/
theorem binary_reduction (hk : 3391 ≤ k) (ok : ExactLP s) :
    (Best G.family w (G.matching (oracle s) w k).1 ∧
      G.TraceBound w s k w (G.matching (oracle s) w k).2) ∧
    (G.FactorResult w (G.factor (oracle s) w k).1 ∧
      G.TraceBound w s k (G.factorWeights w) (G.factor (oracle s) w k).2) := by
  have good := sound ok
  obtain ⟨⟨best,b⟩,⟨res,f⟩⟩ := G.lp_reduction _ w hk good
  exact ⟨⟨best,G.trace_bound w hk ok w _ b (G.matching_calls _ w hk good)
      (G.matching_output _ w hk good)⟩,
    ⟨res,G.trace_bound w hk ok _ _ f (G.factor_calls _ w hk good)
      (G.factor_output _ w hk good)⟩⟩

def maximumMatching : Word m := (G.matching (oracle s) w 3391).1

def maximumFactor : Option (Word m) := (G.factor (oracle s) w 3391).1

/-- User-facing specification on the original edge weights. Every
unsaturated matching competes in the first problem. In the second,
none means exactly that no triangle-free 2-factor exists. -/
theorem optimize_graph (ok : ExactLP s) :
    (G.Feasible (G.maximumMatching s w) ∧
      ∀ X, G.Feasible X → value w X ≤ value w (G.maximumMatching s w)) ∧
    ((G.maximumFactor s w = none ↔ ¬ ∃ X, G.Factor X) ∧
      ∀ X, G.maximumFactor s w = some X →
        G.Factor X ∧ ∀ Y, G.Factor Y → value w Y ≤ value w X) := by
  obtain ⟨⟨⟨feas,best⟩,_⟩,⟨res,_⟩⟩ := G.binary_reduction s w (k := 3391) le_rfl ok
  refine ⟨⟨(G.mem_family _).mp feas,fun X hx => best X ((G.mem_family _).mpr hx)⟩,?_⟩
  change G.FactorResult w (G.maximumFactor s w) at res
  cases h : G.maximumFactor s w with
  | none =>
    rw [h] at res
    exact ⟨iff_of_true rfl res,fun _ e => nomatch e⟩
  | some X =>
    rw [h] at res
    change G.Factor X ∧ _ at res
    refine ⟨iff_of_false (by simp) (fun no => no ⟨X,res.1⟩),?_⟩
    rintro Y e
    cases e
    exact res

end TriangleFree.Graph
