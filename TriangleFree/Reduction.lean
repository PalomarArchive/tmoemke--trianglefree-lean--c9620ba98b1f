-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ConstructFactor
public import TriangleFree.IndexPayload
public import TriangleFree.CountedReplay

@[expose] public section

/-! Exact polynomial-size LP reduction. An execution may be checked from
the replies to just the LPs it visited. The cost records rational input
bits, including RHS and objective, summed over these calls. -/
namespace TriangleFree.Graph
variable {n m k : ℕ} (G : Graph n m) (o : Oracle) (w : Vec m)

def WithinBound (k : ℕ) (objective : Vec m) (log : List (Counted.Call m)) : Prop :=
  log.length ≤ 4 * (m+1) * m^2 * (m.log2+1) ∧
  (log.map (G.callCost (G.build k) objective)).sum ≤
    36*(11+k.log2)*26244^(2*k) * (n+m+weightBits w+1)^(10*k+6)

theorem within_of_payload {log : List (Counted.Call m)} {objective : Vec m}
    (hk : 0 < k) (count : log.length ≤ (m+1)*rounds m)
    (bits : (log.map (G.callCost (G.build k) objective)).sum ≤
      (m+1)*rounds m * Lp.payload n m (indexedDim n m k) (indexedRows n m k) k (weightBits w)) :
    G.WithinBound w k objective log := by
  refine ⟨count.trans ?_,bits.trans (indexedPayload_poly n w hk)⟩
  exact (Nat.mul_le_mul_left (m+1) (rounds_log m)).trans (le_of_eq (by ring))

/-- The same polynomial applies to each of the two runs, measured with
the initial signed rational weights in both cases. -/
theorem lp_reduction (hk : 3391 ≤ k) (ok : o.Sound) :
    (Best G.family w (G.matching o w k).1 ∧
      G.WithinBound w k w (G.matching o w k).2) ∧
    (G.FactorResult w (G.factor o w k).1 ∧
      G.WithinBound w k (G.factorWeights w) (G.factor o w k).2) :=
  ⟨⟨G.matching_best o w hk ok,G.within_of_payload w (by omega)
    (G.matching_calls o w hk ok).1 (G.matching_cost o w hk ok)⟩,
   ⟨G.factor_best o w hk ok,G.within_of_payload w (by omega)
    (G.factor_calls o w hk ok).1 (G.factor_cost o w hk ok)⟩⟩

theorem matching_of_trace (hk : 3391 ≤ k)
    (ans : ∀ c ∈ (G.matching o w k).2, G.AnsweredCall (G.build k) w o c) :
    Best G.family w (G.matching o w k).1 ∧ G.WithinBound w k w (G.matching o w k).2 := by
  obtain ⟨b,ok⟩ := Oracle.exists_sound
  have eq : G.matching o w k = G.matching b w k :=
    G.replay _ _ _ _ _ _ ans ok
  rw [eq]
  exact (G.lp_reduction b w hk ok).1

theorem factor_of_trace (hk : 3391 ≤ k)
    (ans : ∀ c ∈ (G.factor o w k).2, G.AnsweredCall (G.build k) (G.factorWeights w) o c) :
    G.FactorResult w (G.factor o w k).1 ∧
      G.WithinBound w k (G.factorWeights w) (G.factor o w k).2 := by
  obtain ⟨b,ok⟩ := Oracle.exists_sound
  have eq : G.matching o (G.factorWeights w) k = G.matching b (G.factorWeights w) k :=
    G.replay _ _ _ _ _ _ ans ok
  have same : G.factor o w k = G.factor b w k := by unfold factor; rw [eq]
  rw [same]
  exact (G.lp_reduction b w hk ok).2

end TriangleFree.Graph
