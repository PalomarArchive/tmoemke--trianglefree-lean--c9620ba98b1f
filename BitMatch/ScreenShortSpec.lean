-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenShort
public import BitMatch.ScreenTrianglesSpec
public import TriangleFree.InspectShort

@[expose] public section

namespace BitMatch.Scan
open TriangleFree Graph Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

@[simp] theorem tipsOK_spec :
    tipsOK (raw G M s) = G.checkBranches M (scanN s) := by
  apply Bool.eq_iff_iff.mpr
  rw [checkBranches, decide_eq_true_eq]
  simp only [tipsOK,raw_n,all_range,adj_spec,card_range,Bool.and_eq_true,checkTips]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  cases G.checkAdj M (scanN s) x y <;> simp

end BitMatch.Scan
