-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireAssembly

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly
open Graph Finset Wiring
open scoped Classical
variable {n : ℕ}

/-- The terminal gates in the full panel, with their original pin
order, physical locations, reference state, and query data. -/
structure Copy (A B : Stage n) (rep : A.model.Replacement B.model)
    (D : Panel n) (Z : D.State) (L : D.Layout A.graph A.model.w)
    (Y : (separated B.graph B.model.T B.model.w).State) where
  gate : Separation.Index B.model.T → D.I
  inj : Function.Injective gate
  cell : ∀ i, (separated B.graph B.model.T B.model.w).cell i = D.cell (gate i)
  state : ∀ i j, Z (gate i) (Fin.cast (congrArg Cell.width (cell i)) j) = Y i j
  loc : ∀ i j, D.loc (gate i) (Fin.cast (congrArg Cell.width (cell i)) j) =
    some ((separatedTile B.graph B.model.T B.model.w i).loc j)
  empty : ∀ i, L.B (gate i) = ∅
  sites : ∀ i, L.C (gate i) = Separation.sites B.model.T i
  coeff : ∀ i, L.coeff (gate i) = Separation.coeff B.model.T rep.edge A.model.w i

end TriangleFree.Forest.Stage.Assembly
