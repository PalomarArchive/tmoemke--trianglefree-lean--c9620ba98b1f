-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireHybrid
public import TriangleFree.TurnPath

@[expose] public section

namespace TriangleFree.Wiring
open LocalTurn TurnPath Finset
open scoped Classical
variable {k r d : ℕ}

/-- A group of edges at a family of physical stars. The two unmatched
ends of a changed edge have opposite signs before taking turns. -/
structure Track (d k r : ℕ) where
  edges : Finset (Fin k)
  index : Fin k → Fin r
  inj : Function.Injective index
  C : Finset (Fin k)
  sub : C ⊆ edges
  X : Fin d → Word r
  Y : Fin d → Word r
  z : Fin d → Fin r → ℤ
  turn : Fin d → Fin r → Fin r
  good : ∀ v, LocalTurn (X v) (Y v) (z v) (turn v)
  changes : ∀ v i, i ∈ edges → X v (index i) ≠ Y v (index i) → i ∈ C
  pos : ∀ i ∈ C, ∃! v, z v (index i) = 1
  neg : ∀ i ∈ C, ∃! v, z v (index i) = -1

namespace Track
variable (D : Track d k r)

def group := D.edges.image D.index

def step (i j : Fin k) : Prop :=
  i ∈ D.C ∧ j ∈ D.C ∧ ∃ v, D.z v (D.index i) = -1 ∧ D.turn v (D.index i) = D.index j

def leave (v : Fin d) : Finset (Fin r) := exits (D.X v) (D.Y v) (D.turn v) D.group

def Labels (A : Fin d → Word 2) : Prop :=
  ∀ v, (∑ j, (A v j).toNat) = (picked (D.X v) ∩ D.group).card

abbrev Places (A : Fin d → Word 2) :=
  ∀ v, Placement (D.X v) (D.Y v) (D.turn v) D.group (A v)

end Track
end TriangleFree.Wiring
