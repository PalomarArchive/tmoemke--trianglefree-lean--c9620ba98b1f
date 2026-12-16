-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Contact
public import TriangleFree.Layout

@[expose] public section

/-!
The layout after the first cycle, with exactly one group.
Its marks are the left arguments of the real visits.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

noncomputable def layout : Layout (Port n m) where
  wire := B.exteriorMate
  inv := B.exteriorMate_inv
  groups := {Finset.univ.image B.C.left}
  apart := by simp
  present := by
    intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0,B.positive⟩)⟩
  fixed := by
    intro g hg p hp
    rw [Finset.mem_singleton.mp hg] at hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact B.exteriorMate_left i

theorem layout_mark (p : Port n m) :
    B.layout.marked p ↔ ∃ i, B.C.left i = p := by
  simp [Layout.marked,layout]

end TriangleFree.Search.FirstCycle
