-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedLengths
public import TriangleFree.ConstructFactor

@[expose] public section

namespace TriangleFree
namespace Graph
variable {n m k : ℕ} (G : Graph n m) (o : Oracle) (w : Vec m)

/-- The face queries cost one bit each. The potentially longer section
replies occur at most once in each round. -/
theorem matching_output_length (hk : 3391 ≤ k) (ok : o.Sound) :
    ((G.matching o w k).2.flatMap (G.replyCode (G.build k) o w)).length ≤
      rounds m * (m + 4 + 4 * weightBits w) :=
  Counted.optimize_output (G.driver_valid o w hk ok) ((G.mem_family _).mpr G.empty_feasible)
    _ _ _ (G.replyCode_bits _ o w (G.driver_valid o w hk ok))

theorem factor_output_length (hk : 3391 ≤ k) (ok : o.Sound) :
    ((G.factor o w k).2.flatMap (G.replyCode (G.build k) o (G.factorWeights w))).length ≤
      rounds m * (m + 4 + 4 * (weightBits w + m.log2 + 4)) :=
  Counted.optimize_output (G.driver_valid o (G.factorWeights w) hk ok)
    ((G.mem_family _).mpr G.empty_feasible) _ _ _
    (G.factor_replyCode_bits _ o w (G.driver_valid o _ hk ok))

theorem matching_output (hk : 3391 ≤ k) (ok : o.Sound) :
    ((G.matching o w k).2.flatMap (G.replyCode (G.build k) o w)).length ≤
      40 * (n+m+weightBits w+1)^4 := by
  refine (G.matching_output_length o w hk ok).trans ?_
  exact (Nat.mul_le_mul_left _ (by omega)).trans (Counted.output_poly n m (weightBits w))

theorem factor_output (hk : 3391 ≤ k) (ok : o.Sound) :
    ((G.factor o w k).2.flatMap (G.replyCode (G.build k) o (G.factorWeights w))).length ≤
      40 * (n+m+weightBits w+1)^4 :=
  (G.factor_output_length o w hk ok).trans (Counted.output_poly n m (weightBits w))

end Graph
end TriangleFree
