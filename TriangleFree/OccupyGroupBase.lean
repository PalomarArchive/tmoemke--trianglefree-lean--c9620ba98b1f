-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBase

@[expose] public section

namespace TriangleFree.Forest.Tag
variable {n l : ℕ}

/-- A grouping of the columns whose every partial change fits the total. -/
structure Groups {ι : Type} [Fintype ι] (r s : Vec n) (X Y : Word l) (d : ι → Vec n)
    (tag : ι → Finset (Fin l)) : Prop extends Columns r s X Y d tag where
  fits : ∀ D : Finset ι, Fits (∑ i ∈ D, d i) (s-r)

end TriangleFree.Forest.Tag
