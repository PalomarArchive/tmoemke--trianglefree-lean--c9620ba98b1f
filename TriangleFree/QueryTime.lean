-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExactOptimization

@[expose] public section

/-! Complexity composition for a bit-string LP subroutine. Its time
bound is a separate hypothesis. This counts all subroutine invocations
in the actual log, excluding the caller's own work. -/
namespace TriangleFree.Graph
open Counted Service
variable {n m k : ℕ} (G : Graph n m) {s : Service} (w : Vec m)

def oracleWork (cost : List Bool → ℕ) (k : ℕ) (u : Vec m) (log : List (Call m)) : ℕ :=
  (log.map (fun c => cost (G.callBits (G.build k) u c))).sum

def oracleBudget (k n m B a d : ℕ) :=
  2 * (m+1) * m^3 * (a * (4 * (36*(11+k.log2)*26244^(2*k) *
    (n+m+B+1)^(10*k+6)) + 1)^d)

theorem oracleWork_le (cost : List Bool → ℕ) {a d : ℕ}
    (time : ∀ msg, cost msg ≤ a * (msg.length+1)^d) (u : Vec m) (log : List (Call m))
    (h : G.TraceBound w s k u log) (count : log.length ≤ (m+1)*rounds m) :
    G.oracleWork cost k u log ≤ oracleBudget k n m (weightBits w) a d := by
  let msg := G.callBits (G.build k) u
  have num : log.length ≤ 2 * (m+1) * m^3 := by
    refine count.trans ((Nat.mul_le_mul_left _ (rounds_cubic m)).trans (le_of_eq ?_))
    ring
  unfold oracleWork oracleBudget
  refine le_trans (log_cost _ _ ?_) (Nat.mul_le_mul_right _ num)
  intro c hc
  have part : (msg c).length ≤ (log.flatMap msg).length := by
    obtain ⟨l,r,hr⟩ := List.append_of_mem hc
    rw [hr,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
    omega
  exact (time _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (part.trans h.requests) 1) d))

/-- A polynomial-time LP algorithm spends polynomial total time in
each of the two adaptive sequences of calls. -/
theorem oracle_time (hk : 3391 ≤ k) (ok : ExactLP s) (cost : List Bool → ℕ) {a d : ℕ}
    (time : ∀ msg, cost msg ≤ a * (msg.length+1)^d) :
    G.oracleWork cost k w (G.matching (oracle s) w k).2 ≤
        oracleBudget k n m (weightBits w) a d ∧
    G.oracleWork cost k (G.factorWeights w) (G.factor (oracle s) w k).2 ≤
        oracleBudget k n m (weightBits w) a d := by
  obtain ⟨⟨_,h⟩,⟨_,f⟩⟩ := G.binary_reduction s w hk ok
  exact ⟨G.oracleWork_le w cost time _ _ h (G.matching_calls _ w hk (sound ok)).1,
    G.oracleWork_le w cost time _ _ f (G.factor_calls _ w hk (sound ok)).1⟩

end TriangleFree.Graph
