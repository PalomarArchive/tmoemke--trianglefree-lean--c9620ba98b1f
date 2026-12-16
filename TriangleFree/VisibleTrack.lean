-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleColor

@[expose] public section

namespace TriangleFree.Graph
variable {n m : ℕ}

def unionAdj (G : Graph n m) (M N : Word m) (x y : Fin n) : Prop :=
  G.paint M x y = true ∨ G.paint N x y = true

namespace Visible
variable {α : Type*}

def Near (i j : ℕ) : Prop := i ≠ j ∧ i ≤ j+2 ∧ j ≤ i+2

/-- Fourteen distinct vertices carrying the square of a path. Edges not
in this path square need not be absent. -/
structure Track (R : α → α → Prop) (p : ℕ → α) : Prop where
  inj : ∀ i j, i < 14 → j < 14 → p i = p j → i = j
  adj : ∀ i j, i < 14 → j < 14 → Near i j → R (p i) (p j)

end Visible
end TriangleFree.Graph
