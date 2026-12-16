-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Lift

@[expose] public section

namespace TriangleFree.Graph
variable {n m : ℕ}

/-- A local recoloring in the first copy that preserves both full degree
functions must be trivial for a projected indecomposable doubled pair. -/
def Rigid (G : Graph n m) (M N : Word m) : Prop :=
  ∀ U V, G.Feasible U → G.Feasible V → Split M N U V →
    G.degree U = G.degree M → G.degree V = G.degree N → U = M ∨ V = M

end TriangleFree.Graph
