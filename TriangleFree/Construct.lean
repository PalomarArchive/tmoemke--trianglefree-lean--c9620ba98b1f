-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SurveyScreen
public import TriangleFree.IndexEntry
public import TriangleFree.IndexVector
public import TriangleFree.CountedOracle
public import TriangleFree.CountedOutcome
public import TriangleFree.LpTrace

@[expose] public section

/-! No optimization over a family of words is needed to generate the
ordinary rational LPs. The same generator works for both objectives. -/
namespace TriangleFree.Graph
variable {n m k : ℕ} (G : Graph n m) (o : Oracle) (w : Vec m)

def build (k : ℕ) (M : Word m) : Lift m (indexedDim n m k) (indexedRows n m k) :=
  G.tabulatedLift M k (G.accept M)

theorem build_cone (k : ℕ) (M : Word m) :
    G.cone M (G.build k M) = G.cone M (G.system k M) := by
  rw [build,G.tabulatedLift_eq]
  exact funext fun y => propext (G.indexed_cone (fun s _ => G.accept_iff M s) y)

theorem build_entries (hk : 0 < k) (M : Word m) :
    (∀ i j, SmallEntry k ((G.build k M).edgeRow i j)) ∧
    ∀ i j, SmallEntry k ((G.build k M).auxRow i j) := by
  rw [build,G.tabulatedLift_eq]
  exact G.indexed_entries (fun s _ => G.accept_iff M s) hk

theorem build_exact (hk : 3391 ≤ k) {M : Word m} (hm : G.Feasible M) :
    Exact G.family M (G.cone M (G.build k M)) := by
  rw [G.build_cone]
  exact (G.fixed_budget hm hk).1

def driver (k : ℕ) : Solver m := fun M => G.oracleReply o M (G.build k M) w

theorem driver_correct (hk : 3391 ≤ k) (ok : o.Sound) (M : Word m) (hm : M ∈ G.family) :
    Correct M (G.cone M (G.system k M)) w (G.driver o w k M) := by
  rw [← G.build_cone]
  exact G.oracleReply_correct o M _ w (G.build_exact hk ((G.mem_family M).mp hm)) ok

theorem driver_valid (hk : 3391 ≤ k) (ok : o.Sound) : Valid G.family w (G.driver o w k) :=
  G.fixed_valid w _ hk (G.driver_correct o w hk ok)

/-- A word and the list of LP requests made to obtain it. -/
def matching (k : ℕ) : Word m × List (Counted.Call m) :=
  Counted.optimize (G.driver o w k) emptyWord (rounds m)

theorem matching_best (hk : 3391 ≤ k) (ok : o.Sound) :
    Best G.family w (G.matching o w k).1 :=
  G.counted_matching w _ hk (G.driver_correct o w hk ok)

theorem matching_calls (hk : 3391 ≤ k) (ok : o.Sound) :
    let calls := (G.matching o w k).2
    calls.length ≤ (m+1)*rounds m ∧ ∀ c ∈ calls, c.Legal G.family (G.driver o w k) :=
  G.counted_calls w _ hk (G.driver_correct o w hk ok)

theorem matching_cost (hk : 3391 ≤ k) (ok : o.Sound) :
    ((G.matching o w k).2.map (G.callCost (G.build k) w)).sum ≤
      (m+1)*rounds m * Lp.payload n m (indexedDim n m k) (indexedRows n m k) k (weightBits w) :=
  G.trace_bits _ w (by omega) (fun M _ => G.build_entries (by omega) M) (G.driver_valid o w hk ok)

end TriangleFree.Graph
