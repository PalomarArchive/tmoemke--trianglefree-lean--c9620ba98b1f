-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FacePivot
public import StrongFace.FaceScan
public import StrongFace.FaceCoeff

/-!
# Materialized data for the integer controller

Keep the function interface to the mathematical algorithm but evaluate each
entry of a retained vector or matrix once. All determinant and adjugate
lookups in this implementation read the stored state.
-/

@[expose] public section

namespace StrongFace

variable {m : ℕ}

/-- Store the entries of p before returning an indexed view. -/
@[macro_inline] def freeze (p : Z m) : Z m :=
  let a := Array.ofFn p
  fun i => a[i.val]'(by simpa only [a, Array.size_ofFn] using i.isLt)

theorem freeze_eq (p : Z m) : freeze p = p := by
  funext i
  simp only [freeze, Array.getElem_ofFn]

/-- Materialize both the rows and their entries. -/
@[macro_inline] def freezeMat (M : Mat m) : Mat m :=
  let a := Array.ofFn fun i => Array.ofFn (M i)
  Matrix.of fun i j =>
    let row := a[i.val]'(by simpa only [a, Array.size_ofFn] using i.isLt)
    row[j.val]'(by simpa only [row, a, Array.getElem_ofFn, Array.size_ofFn] using j.isLt)

theorem freezeMat_eq (M : Mat m) : freezeMat M = M := by
  apply Matrix.ext
  intro i j
  simp only [freezeMat, Matrix.of_apply, Array.getElem_ofFn]

/-- The m dot products are shared by all m² adjugate entries. -/
def advance (c : Cofactors m) (j : Fin m) (d : Z m) : Cofactors m :=
  let u := freeze (c.products d)
  let cols := freezeMat (Matrix.of fun k i => c.numerator u j k i / c.D)
  ⟨u j, fun k => cols k⟩

theorem advance_eq (c : Cofactors m) (j : Fin m) (d : Z m) :
    advance c j d = c.pivot j d := by
  simp only [advance, freeze_eq, freezeMat_eq, Cofactors.pivot]
  rfl

theorem advance_spec {M : Mat m} (hn : M.det ≠ 0) (j : Fin m) (d : Z m) :
    advance (Cofactors.ofMatrix M) j d = Cofactors.ofMatrix (M.updateRow j d) :=
  (advance_eq _ _ _).trans (Cofactors.pivot_spec hn j d)

def fastScan (J I : Finset (Fin m)) (c : Cofactors m) (p x : Z m) (B : ℤ)
    (ans : Fin m → Bool → Z m) : Option (Fin m × Z m) :=
  let slots := (List.finRange m).flatMap (fun j => [(j,false),(j,true)])
  let improving := slots.find? (fun ⟨j,s⟩ =>
    let r := test p (c.v j) B s
    decide (j ∈ J ∧ j ∉ I ∧ r ⬝ᵥ x < r ⬝ᵥ ans j s))
  improving.map (fun ⟨j,s⟩ => (j,ans j s))

def fastCut (c : Cofactors m) (M : Mat m) (I : Finset (Fin m)) (p : Z m) : Z m :=
  fun k => c.D.sign * (c.D * p k - ∑ i ∈ I, c.v i k * (M i ⬝ᵥ p))

def fastTransform (c : Cofactors m) (M : Mat m) (I : Finset (Fin m)) (C : Mat m) : Mat m :=
  Matrix.of fun k j =>
    c.D.sign * ∑ i ∈ I, c.v i k * (M i ⬝ᵥ (fun l => C l j))

theorem fastScan_spec (J I : Finset (Fin m)) (M : Mat m) (p x : Z m) (B : ℤ)
    (ans : Fin m → Bool → Z m) :
    fastScan J I (Cofactors.ofMatrix M) p x B ans = scan J I M p x B ans := rfl

theorem fastCut_spec (M : Mat m) (I : Finset (Fin m)) (p : Z m) :
    fastCut (Cofactors.ofMatrix M) M I p = cut M I p := rfl

theorem fastTransform_spec (M : Mat m) (I : Finset (Fin m)) (C : Mat m) :
    fastTransform (Cofactors.ofMatrix M) M I C = transform M I C := rfl

end StrongFace
