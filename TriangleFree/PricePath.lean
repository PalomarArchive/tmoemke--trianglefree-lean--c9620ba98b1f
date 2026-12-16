-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Orientation
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
The obstruction in Orientation is separated from the initial prices
by a set where a positive fee precludes any maximizing zero witness.
-/
namespace TriangleFree.Orientation
noncomputable section

def reward (p q f : ℝ) (Y : Word 4) : ℝ :=
  (scoreB Y : ℝ) + f * asScalar (markB Y) + p * asScalar (Y 2) + q * asScalar (Y 3)

theorem crossing {p q f : ℝ} (pos : 0 < f) (price : p + q = 2)
    {Y : Word 4} (top : MaxWord B (reward p q f) Y) : markB Y = true := by
  by_contra off
  have zero : reward p q f Y = 0 := by
    have mem := top.1
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [reward,scoreB,asScalar,markB,b₀,b₁,b₂,b₃,b₄] at *
    linarith
  have le := top.2 b₃ (by decide)
  have le' := top.2 b₄ (by decide)
  rw [zero] at le le'
  norm_num [reward,scoreB,asScalar,markB,b₃,b₄] at le le'
  linarith

theorem no_path (p q f : ℝ → ℝ)
    (cont : ContinuousOn (fun t => p t + q t) (Set.Icc 0 1))
    (start : p 0 + q 0 = 0) (finish : 2 ≤ p 1 + q 1)
    (pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < f t)
    (zero : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ Y,
      MaxWord B (reward (p t) (q t) (f t)) Y ∧ markB Y = false) : False := by
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one cont
    (show (2 : ℝ) ∈ Set.Icc (p 0 + q 0) (p 1 + q 1) from ⟨by linarith,finish⟩)
  have atTime : t ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩
    intro e
    subst t
    change p 0 + q 0 = 2 at eq
    linarith
  obtain ⟨Y,top,off⟩ := zero t atTime
  exact Bool.noConfusion (off.symm.trans (crossing (pos t atTime) eq top))

end
end TriangleFree.Orientation
