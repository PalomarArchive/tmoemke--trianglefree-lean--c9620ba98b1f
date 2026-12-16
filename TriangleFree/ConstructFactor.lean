-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Construct

@[expose] public section

namespace TriangleFree.Graph
variable {n m k : ℕ} (G : Graph n m) (o : Oracle) (w : Vec m)

/-- The adjusted objective prioritizes saturation. The final degree check
distinguishes infeasibility from a light or negative optimum. -/
def factor (k : ℕ) : Option (Word m) × List (Counted.Call m) :=
  let r := G.matching o (G.factorWeights w) k
  (if ∀ v, G.degree r.1 v = 2 then some r.1 else none, r.2)

def FactorResult : Option (Word m) → Prop
  | none => ¬ ∃ X, G.Factor X
  | some X => G.Factor X ∧ ∀ Y, G.Factor Y → value w Y ≤ value w X

theorem factor_best (hk : 3391 ≤ k) (ok : o.Sound) :
    G.FactorResult w (G.factor o w k).1 := by
  let X := (G.matching o (G.factorWeights w) k).1
  have best : Best G.family (G.factorWeights w) X :=
    G.matching_best o _ hk ok
  have result := G.best_factor_or_infeasible best
  change G.FactorResult w (if ∀ v, G.degree X v = 2 then some X else none)
  split
  · next full =>
      have feasible : G.Factor X := ⟨(G.mem_family X).mp best.1,full⟩
      exact result.resolve_right (fun no => no ⟨X,feasible⟩)
  · next missing =>
      exact result.resolve_left (fun yes => missing yes.1.2)

theorem factor_calls (hk : 3391 ≤ k) (ok : o.Sound) :
    let calls := (G.factor o w k).2
    calls.length ≤ (m+1)*rounds m ∧
      ∀ c ∈ calls, c.Legal G.family (G.driver o (G.factorWeights w) k) :=
  G.matching_calls o _ hk ok

theorem factor_cost (hk : 3391 ≤ k) (ok : o.Sound) :
    ((G.factor o w k).2.map (G.callCost (G.build k) (G.factorWeights w))).sum ≤
      (m+1)*rounds m * Lp.payload n m (indexedDim n m k) (indexedRows n m k) k (weightBits w) :=
  G.factor_trace_bits _ w (by omega) (fun M _ => G.build_entries (by omega) M)
    (G.driver_valid o _ hk ok)

end TriangleFree.Graph
