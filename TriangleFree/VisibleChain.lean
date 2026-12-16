-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleTrack

@[expose] public section

namespace TriangleFree.Graph.Visible

variable {α : Type*} [DecidableEq α]

structure Chain (R : α → α → Prop) (T : ℕ → Finset α) : Prop where
  card : ∀ i, i < 20 → (T i).card = 3
  clique : ∀ i, i < 20 → ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → R x y
  next : ∀ i, i+1 < 20 → (T i ∩ T (i+1)).card = 2
  far : ∀ i j, i+1 < j → j < 20 → (T i ∩ T j).card ≤ 1

end TriangleFree.Graph.Visible
