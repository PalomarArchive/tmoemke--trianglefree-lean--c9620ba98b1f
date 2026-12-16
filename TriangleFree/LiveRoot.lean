-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ZeroTransport
public import TriangleFree.Reach

@[expose] public section

/-! Search on the full layout, including the copies at active centers. -/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a))

noncomputable def net : Network (Port n m ⊕ Port n m) where
  mate := X.L.mate
  inv := X.L.mate_inv
  edge := X.turn
  sym := X.L.turn_symm X.bits (fun _ _ => Link.symm) _ _
  ok z := X.bits z = X.bits (X.L.mate z)
  paired z := by rw [X.L.mate_inv, eq_comm]
  root := a
  bad := bad

end TriangleFree.Search.Position
