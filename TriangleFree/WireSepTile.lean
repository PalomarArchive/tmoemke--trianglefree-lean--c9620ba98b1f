-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePanel

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m : ℕ}

/-- A cell with one exposed port location per bit representing a fixed set
of edges. The local predicate may inspect only those edges. -/
structure Tile (G : Graph n m) (w : Vec m) (E : Finset (Fin m)) (ok : Word m → Prop) where
  cell : Cell
  loc : Fin cell.width → Fin n
  valid : ∀ X Y : Word m, (∀ e ∈ E, X e = Y e) → ok X → ok Y
  read : ∀ X, ok X → ∃ A ∈ cell.S,
    (∀ i, (∑ j, if loc j = i then bit (A j) else 0) = ∑ e ∈ E, G.incidence i e * bit (X e)) ∧
    cell.F A = ∑ e ∈ E, w e * bit (X e)
  write : ∀ A ∈ cell.S, ∃ X, ok X ∧
    (∀ i, (∑ j, if loc j = i then bit (A j) else 0) = ∑ e ∈ E, G.incidence i e * bit (X e)) ∧
    cell.F A = ∑ e ∈ E, w e * bit (X e)

end TriangleFree.Wiring
