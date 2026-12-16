-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Comparison

@[expose] public section

namespace TriangleFree.Dual
variable {m : ℕ}

def TwoBits (ok : Fin m → Prop) (X : Word m) : Prop :=
  (∀ i, X i = true → ok i) ∧ (∑ i, bit (X i)) = 2

end TriangleFree.Dual
