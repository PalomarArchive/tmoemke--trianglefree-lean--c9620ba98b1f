-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectShort

@[expose] public section

/-! Each round compares a subset of the triangle table against the full table. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} (G : Graph n m)

theorem reach_candidates (M N : Word m) (A : Finset (Fin n)) :
    (∑ j ∈ range 38, (G.checkReach M N A j).card * (G.checkTriangles M N).card) ≤
      38 * n^6 := by
  refine le_trans (b := ∑ _j ∈ range 38, n^6) (sum_le_sum ?_) ?_
  · intro j _
    have ct := G.checkTriangles_card M N
    exact le_trans (Nat.mul_le_mul ((card_le_card (G.checkReach_sub M N A j)).trans ct) ct)
      (le_of_eq (by ring))
  simp

end TriangleFree.Graph
