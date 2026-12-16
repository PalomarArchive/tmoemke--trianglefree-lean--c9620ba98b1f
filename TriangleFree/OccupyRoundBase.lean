-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftFuse

@[expose] public section

namespace TriangleFree.Forest.Tag
variable {n : ℕ}

/-- A packet may spend part of its two units on a nonnegative tag. -/
def Short (z : Vec n) (k : ℕ) : Prop :=
  (∀ v, ∃ t : ℤ, z v = t) ∧ (∑ v, |z v|) + (k : ℚ) ≤ 2

end TriangleFree.Forest.Tag
