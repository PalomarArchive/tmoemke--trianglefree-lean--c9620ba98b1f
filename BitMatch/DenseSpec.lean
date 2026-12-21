-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.DenseProof
public import TriangleFree.Construct

@[expose] public section

/-! Specialize the dense matrix construction to the lift used by the optimizer. -/
namespace BitMatch.Dense
open TriangleFree

set_option synthInstance.maxSize 1024

variable {n m : ℕ} (G : Graph n m) (M : Word m)

theorem build_spec (k : ℕ) (sc : Screen) (hk : 0 < k)
    (h : ∀ s : Finset (Fin n × Graph.Star m), s.card ≤ k →
      sc (n,List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)),
        List.ofFn M,cellCode s) = G.accept M s) :
    build k sc (n,List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)),List.ofFn M) =
      List.ofFn (fun i => List.ofFn (Fin.append
        ((G.build k M).edgeRow i) ((G.build k M).auxRow i))) := by
  exact tabulated_spec G M (G.accept M) k sc hk h

end BitMatch.Dense
