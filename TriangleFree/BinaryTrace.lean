-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BinaryOracle
public import TriangleFree.Reduction
public import TriangleFree.CountedOutput
public import TriangleFree.InspectTrace
public import TriangleFree.DigitsColumns

@[expose] public section

namespace TriangleFree.Graph
open Counted Service
variable {n m k : ℕ} (G : Graph n m) {s : Service} (w : Vec m)

theorem served_call (hk : 3391 ≤ k) (ok : ExactLP s) (c : Call m)
    (legal : c.Legal G.family (G.driver (oracle s) w k)) :
    s (G.callBits (G.build k) w c) = G.replyCode (G.build k) (oracle s) w c := by
  cases c with
  | sectionLP M =>
    have exactK := G.build_exact hk ((G.mem_family M).mp legal)
    exact (exact_max ok _ (G.normal_answer_exists _ _ w exactK)).2
  | faceLP M v Z => exact (exact_check ok _).2

/-- Count actual calls, transmitted bits in both directions, and the
specified candidate tests and auxiliary comparisons for dense construction.
All costs refer to the unmodified input weights w. -/
structure TraceBound (s : Service) (k : ℕ) (u : Vec m) (log : List (Call m)) : Prop where
  calls : log.length ≤ 4 * (m+1) * m^2 * (m.log2+1)
  requests : (log.flatMap (G.callBits (G.build k) u)).length ≤
    4 * (36*(11+k.log2)*26244^(2*k) * (n+m+weightBits w+1)^(10*k+6))
  responses : (log.flatMap (fun c => s (G.callBits (G.build k) u c))).length ≤
    40 * (n+m+weightBits w+1)^4
  candidates : (log.map (G.callCandidates k)).sum ≤ (m+1)*rounds m * buildBudget n m k

theorem trace_bound (hk : 3391 ≤ k) (ok : ExactLP s) (u : Vec m) (log : List (Call m))
    (bounds : G.WithinBound w k u log)
    (legal : log.length ≤ (m+1)*rounds m ∧ ∀ c ∈ log, c.Legal G.family (G.driver (oracle s) u k))
    (responses : (log.flatMap (G.replyCode (G.build k) (oracle s) u)).length ≤
      40 * (n+m+weightBits w+1)^4) :
    G.TraceBound w s k u log := by
  refine ⟨bounds.1,(G.stream_length _ _ _).trans (Nat.mul_le_mul_left 4 bounds.2),?_,
    G.inspection_trace (by omega) legal.1⟩
  have eq : log.flatMap (fun c => s (G.callBits (G.build k) u c)) =
      log.flatMap (G.replyCode (G.build k) (oracle s) u) := by
    apply List.flatMap_congr
    exact fun c hc => G.served_call u hk ok c (legal.2 c hc)
  rwa [eq]

end TriangleFree.Graph
