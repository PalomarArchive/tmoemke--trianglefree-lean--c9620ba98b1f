-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectChain
public import TriangleFree.InspectReach

@[expose] public section

/-! Reject a third tip before searching for a chain. This limits the
number of candidates generated at every chain extension. -/
namespace TriangleFree.Graph
open Finset Visible
variable {n m : ℕ} (G : Graph n m) {M N : Word m}

def checkTips (M N : Word m) (x y : Fin n) : Finset (Fin n) :=
  univ.filter fun z => G.checkAdj M N x z = true ∧ G.checkAdj M N y z = true

theorem checkTips_eq (M N : Word m) (x y : Fin n) :
    G.checkTips M N x y = G.tips M N x y := by
  ext z
  simp only [checkTips,mem_filter,checkAdj_iff,tips]

def checkBranches (M N : Word m) : Bool :=
  decide (∀ x y, G.checkAdj M N x y = true → (G.checkTips M N x y).card ≤ 2)

theorem checkBranches_iff : G.checkBranches M N = true ↔
    ∀ x y, G.unionAdj M N x y → (G.tips M N x y).card ≤ 2 := by
  simp only [checkBranches,decide_eq_true_eq,checkTips_eq,checkAdj_iff]

def checkShort (M N : Word m) : Bool :=
  if G.checkBranches M N then decide (G.checkChains M N 20 = ∅) else false

theorem checkShort_iff : G.checkShort M N = true ↔ G.Short M N := by
  unfold checkShort
  split
  · rename_i h
    rw [decide_eq_true_eq,checkChains_empty]
    exact ⟨fun stop => ⟨G.checkBranches_iff.mp h,stop⟩,Short.stop⟩
  rename_i h
  exact ⟨fun eq => (Bool.false_ne_true eq).elim,fun hs => (h (G.checkBranches_iff.mpr hs.tips)).elim⟩

end TriangleFree.Graph
