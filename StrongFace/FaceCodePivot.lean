-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCode

/-!
# Integer circuits for the cofactor update and the two projections

The pivot computes the vector of dot products once. The two projections
share one circuit for the sum over the active rows. The transform feeds
this circuit one column at a time.
-/

@[expose] public section

namespace StrongFace.Code

namespace PivotCode

abbrev Input (m : ℕ) := Cofactors m × Fin m × Z m

/-- All dot products of the new row with the old columns. -/
def products (m : ℕ) : Code m (Input m) (Z m) :=
  .tab <|
    let d : Code m (Input m × Fin m) (Z m) := .seq .left (.seq .right .right)
    let cols : Code m (Input m × Fin m) (Fin m → Z m) :=
      .seq .left (.seq .left (.seq .fromCof .right))
    .seq (.both d (.seq (.both cols .right) .get)) .dot

abbrev Cell (m : ℕ) := ((Input m × Z m) × Fin m) × Fin m

/-- Evaluate one entry of the updated table by exact division. -/
def entry (m : ℕ) : Code m (Cell m) ℤ :=
  let ctx : Code m (Cell m) (Input m × Z m) := .seq .left .left
  let u := ctx.seq .right
  let j := ctx.seq (.seq .left (.seq .right .left))
  let k : Code m (Cell m) (Fin m) := .seq .left .right
  let i : Code m (Cell m) (Fin m) := .right
  let cof := ctx.seq (.seq .left (.seq .left .fromCof))
  let D := cof.seq .left
  let v := cof.seq .right
  let vk := ((v.both k).seq .get |>.both i).seq .get
  let vj := ((v.both j).seq .get |>.both i).seq .get
  let uj := (u.both j).seq .get
  let uk := (u.both k).seq .get
  let correction := ((branch ((j.both k).seq .eqIx) D .z0).both uk).seq .sub
  let num := (((uj.both vk).seq .mul).both ((correction.both vj).seq .mul)).seq .add
  (num.both D).seq .quot

end PivotCode

open PivotCode

def pivot (m : ℕ) : Code m (Cofactors m × Fin m × Z m) (Cofactors m) :=
  .seq (.both .copy (products m)) <|
    let j : Code m (Input m × Z m) (Fin m) := .seq .left (.seq .right .left)
    let newD : Code m (Input m × Z m) ℤ := .seq (.both .right j) .get
    .seq (.both newD (.tab (.tab (entry m)))) .toCof

variable {m : ℕ} (O : Z m → Z m) (g : Z m → Bool)

theorem eval_pivot (c : Cofactors m) (j : Fin m) (d : Z m) :
    eval O g (pivot m) (c,j,d) = advance c j d := by
  rw [advance_eq]
  simp only [pivot, products, entry, eval, Cofactors.pivot, Cofactors.numerator,
    Cofactors.products, Cofactors.correction]
  congr 1
  funext k i
  by_cases h : j = k <;> simp [h]

theorem size_pivot (m : ℕ) : size (pivot m) = 131*m^2 + 22*m + 17 := by
  simp only [pivot, products, entry, size]
  ring

namespace PivotCode

abbrev Projection (m : ℕ) := Cofactors m × Mat m × Mask m × Z m
abbrev MatrixInput (m : ℕ) := Cofactors m × Mat m × Mask m × Mat m

/-- A row of the old basis applied to an integer vector, multiplied by
one cofactor. -/
def term (m : ℕ) : Code m ((Projection m × Fin m) × Fin m) ℤ :=
  let ctx : Code m ((Projection m × Fin m) × Fin m) (Projection m) := .seq .left .left
  let k : Code m ((Projection m × Fin m) × Fin m) (Fin m) := .seq .left .right
  let i : Code m ((Projection m × Fin m) × Fin m) (Fin m) := .right
  let v := ctx.seq (.seq .left (.seq .fromCof .right))
  let a := ((v.both i).seq .get |>.both k).seq .get
  let rowsM := ctx.seq (.seq .right (.seq .left .rows))
  let row := (rowsM.both i).seq .get
  let p := ctx.seq (.seq .right (.seq .right .right))
  (a.both ((row.both p).seq .dot)).seq .mul

def selectedSum (m : ℕ) : Code m (Projection m × Fin m) ℤ :=
  let I : Code m (Projection m × Fin m) (Mask m) := .seq .left (.seq .right (.seq .right .left))
  .seq (.both I (.tab (term m))) .sumOn

def determinant (m : ℕ) : Code m (Projection m × Fin m) ℤ :=
  .seq .left (.seq .left (.seq .fromCof .left))

/-- Select one column of the linear forms that represent the current weights. -/
def column (m : ℕ) : Code m (MatrixInput m × Fin m) (Projection m) :=
  let c : Code m (MatrixInput m × Fin m) (Cofactors m) := .seq .left .left
  let M : Code m (MatrixInput m × Fin m) (Mat m) := .seq .left (.seq .right .left)
  let I : Code m (MatrixInput m × Fin m) (Mask m) := .seq .left (.seq .right (.seq .right .left))
  let C : Code m (MatrixInput m × Fin m) (Fin m → Z m) :=
    .seq .left (.seq .right (.seq .right (.seq .right .rows)))
  let v : Code m (MatrixInput m × Fin m) (Z m) :=
    .tab (.seq (.both (.seq (.both (.seq .left C) .right) .get) (.seq .left .right)) .get)
  .both c (.both M (.both I v))

def transpose (m : ℕ) : Code m (Fin m → Z m) (Mat m) :=
  .seq (.tab (.tab (.seq
    (.both (.seq (.both (.seq .left .left) .right) .get) (.seq .left .right)) .get))) .asMat

end PivotCode

def cutProgram (m : ℕ) : Code m (Cofactors m × Mat m × Mask m × Z m) (Z m) :=
  .tab <|
    let p : Code m (Projection m × Fin m) (Z m) := .seq .left (.seq .right (.seq .right .right))
    let lead := ((determinant m).both ((p.both .right).seq .get)).seq .mul
    let residual := (lead.both (selectedSum m)).seq .sub
    (((determinant m).seq .sgn).both residual).seq .mul

def transformProgram (m : ℕ) : Code m (Cofactors m × Mat m × Mask m × Mat m) (Mat m) :=
  let applyColumn : Code m (Projection m) (Z m) :=
    .tab ((((determinant m).seq .sgn).both (selectedSum m)).seq .mul)
  .seq (.tab ((column m).seq applyColumn)) (transpose m)

theorem eval_cutProgram (c : Cofactors m) (M : Mat m) (I : Mask m) (p : Z m) :
    eval O g (cutProgram m) (c,M,I,p) = fastCut c M I p := by
  simp only [cutProgram, determinant, selectedSum, term, eval]
  rfl

theorem eval_transformProgram (c : Cofactors m) (M : Mat m) (I : Mask m) (C : Mat m) :
    eval O g (transformProgram m) (c,M,I,C) = fastTransform c M I C := by
  simp only [transformProgram, column, transpose, determinant, selectedSum, term, eval, fastTransform]

theorem size_cutProgram (m : ℕ) : size (cutProgram m) = 48*m^2 + 48*m + 1 := by
  simp only [cutProgram, determinant, selectedSum, term, size]
  ring

theorem size_transformProgram (m : ℕ) : size (transformProgram m) = 48*m^3 + 60*m^2 + 24*m + 5 := by
  simp only [transformProgram, column, transpose, determinant, selectedSum, term, size]
  ring

end StrongFace.Code
