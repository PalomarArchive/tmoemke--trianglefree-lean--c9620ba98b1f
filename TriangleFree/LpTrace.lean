-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpCalls
public import TriangleFree.CountedRun

@[expose] public section

namespace TriangleFree

namespace Graph
open Lp Counted
variable {n m d r k : ℕ} (G : Graph n m) {solve : Solver m}

theorem log_cost (cost : Call m → ℕ) {B : ℕ} (calls : List (Call m))
    (bound : ∀ c ∈ calls, cost c ≤ B) :
    (calls.map cost).sum ≤ calls.length * B := by
  induction calls with
  | nil => simp
  | cons c calls ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun t ht => bound t (List.mem_cons_of_mem _ ht)))
      (bound c List.mem_cons_self)

theorem trace_bits_of (cost : Call m → ℕ) {B : ℕ} {w : Vec m}
    (ok : Valid G.family w solve) (bound : ∀ c, c.Legal G.family solve → cost c ≤ B) :
    let calls := (Counted.optimize solve emptyWord (rounds m)).2
    (calls.map cost).sum ≤ (m+1)*rounds m * B := by
  have legal := Counted.optimize_legal ok ((G.mem_family _).mpr G.empty_feasible) (rounds m)
  exact (log_cost cost _ (fun c hc => bound c (legal c hc))).trans
    (Nat.mul_le_mul_right _ (Counted.optimize_bound _ _ _))

/-- Total LP input payload, summed over all actual requests. This
includes every repeated matrix, all elementary rows and every failed
coordinate test, and uses the original weight encoding as the parameter. -/
theorem trace_bits (L : Word m → Lift m d r) (w : Vec m) (hk : 0 < k)
    (small : ∀ M ∈ G.family, (∀ i j, SmallEntry k ((L M).edgeRow i j)) ∧
      ∀ i j, SmallEntry k ((L M).auxRow i j))
    (ok : Valid G.family w solve) :
    let calls := (Counted.optimize solve emptyWord (rounds m)).2
    (calls.map (G.callCost L w)).sum ≤ (m+1)*rounds m * payload n m d r k (weightBits w) :=
  G.trace_bits_of _ ok (G.call_bits L w hk small ok)

/-- The same total bound in terms of the *unmodified* objective applies
to the factor reduction with its degree bonus. -/
theorem factor_trace_bits (L : Word m → Lift m d r) (w : Vec m) (hk : 0 < k)
    (small : ∀ M ∈ G.family, (∀ i j, SmallEntry k ((L M).edgeRow i j)) ∧
      ∀ i j, SmallEntry k ((L M).auxRow i j))
    (ok : Valid G.family (G.factorWeights w) solve) :
    let calls := (Counted.optimize solve emptyWord (rounds m)).2
    (calls.map (G.callCost L (G.factorWeights w))).sum ≤
      (m+1)*rounds m * payload n m d r k (weightBits w) :=
  G.trace_bits_of _ ok (G.factor_call_bits L w hk small ok)

end Graph

end TriangleFree
