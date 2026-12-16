-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpEncode
public import TriangleFree.LpCalls

@[expose] public section

namespace TriangleFree

namespace Graph
variable {n m d r : ℕ} (G : Graph n m)

/-- The leading bit distinguishes an optimal-value request from a
feasibility test. It is included in the length estimate. -/
def callBits (L : Word m → Lift m d r) (w : Vec m) : Counted.Call m → List Bool
  | .sectionLP M => false :: (G.normalLP M (L M) w).encode
  | .faceLP M v Z => true :: (G.faceLP M (L M) w v Z).encode

theorem callBits_length (L : Word m → Lift m d r) (w : Vec m) (c : Counted.Call m) :
    (G.callBits L w c).length ≤ 4 * G.callCost L w c := by
  cases c with
  | sectionLP M => exact (G.normalLP M (L M) w).tagged_length _ (by omega)
  | faceLP M v Z => exact (G.faceLP M (L M) w v Z).tagged_length _ (by omega)

/-- Bit length of the concatenation of all requests in an execution
log. A log may contain any number of repeated or unsuccessful trials. -/
theorem stream_length (L : Word m → Lift m d r) (w : Vec m) (log : List (Counted.Call m)) :
    (log.flatMap (G.callBits L w)).length ≤ 4 * (log.map (G.callCost L w)).sum := by
  induction log with
  | nil => simp
  | cons c log ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (G.callBits_length L w c) ih

end Graph

end TriangleFree
