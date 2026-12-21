-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankCore
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Integer row contractions for strict separation. The machine uses
lists with unary indices. A transposed product gives the objective passed
to the optimizer, and the forward product transports its answer. -/
namespace RationalLP.Strict
open Matrix

abbrev State := List (List ℤ) × List ℤ

variable {m : ℕ}

def matrixRows (A : Matrix (Fin m) (Fin m) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (A i)

def pack (A : Matrix (Fin m) (Fin m) ℤ) (y : Fin m → ℤ) : State :=
  (matrixRows A, List.ofFn y)

def start (d : ℕ) : State :=
  ((List.range d).map (fun i =>
    (List.range d).map fun j => if decide (i = j) then 1 else 0), List.replicate d 0)

def dotRow (x y : List ℤ) : ℤ :=
  ((List.range x.length).map fun i => x.getD i 0 * y.getD i 0).sum

def act (A : List (List ℤ)) (x : List ℤ) : List ℤ :=
  A.map fun r => dotRow r x

def priceVec (s : State) : List ℤ :=
  (List.range s.2.length).map fun j =>
    dotRow s.2 (s.1.map fun r => r.getD j 0)

def normalized (N : ℕ) (u : List ℤ) : List ℤ :=
  let q := (u.map Int.natAbs).foldl max 0
  u.map fun t => (scale u.length N : ℤ) * t / (q : ℤ)

def changeRows (N : ℕ) (v : List ℤ) : List (List ℤ) :=
  (List.range v.length).map fun i =>
    (List.range v.length).map fun j =>
      (if decide (i = j) then (denom v.length N : ℤ) else 0) - v.getD i 0 * v.getD j 0

def move (N : ℕ) (s : State) (a : List ℤ) : State :=
  let v := normalized N (act s.1 a)
  ((changeRows N v).map (fun r => priceVec (s.1,r)),
   (List.range s.2.length).map fun j => s.2.getD j 0 + v.getD j 0)

private theorem tab {α : Type} {f : ℕ → α} {g : Fin m → α}
    (h : ∀ i, f i.val = g i) : (List.range m).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact h ⟨j,by simpa using hj⟩

private theorem entry (x : Fin m → ℤ) (i : Fin m) :
    (List.ofFn x).getD i.val 0 = x i := by
  simp [List.getD_eq_getElem?_getD]

theorem start_eq (m : ℕ) : start m = pack (m:=m) 1 0 := by
  unfold start pack matrixRows
  apply Prod.ext
  · refine tab fun i => tab fun j => ?_
    simp [Matrix.one_apply, Fin.ext_iff]
  · change List.replicate m (0:ℤ) = List.ofFn (fun _ : Fin m => (0:ℤ))
    rw [List.ofFn_const]

theorem dotRow_eq (x y : Fin m → ℤ) :
    dotRow (List.ofFn x) (List.ofFn y) = x ⬝ᵥ y := by
  unfold dotRow dotProduct
  rw [List.length_ofFn, ← List.sum_ofFn]
  exact congrArg List.sum (tab (fun i => by rw [entry,entry]))

theorem act_eq (A : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) :
    act (matrixRows A) (List.ofFn x) = List.ofFn (A *ᵥ x) := by
  rw [act,matrixRows,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => dotRow_eq (A i) x)

theorem priceVec_eq (A : Matrix (Fin m) (Fin m) ℤ) (y : Fin m → ℤ) :
    priceVec (pack A y) = List.ofFn (y ᵥ* A) := by
  simp only [priceVec,pack,List.length_ofFn]
  apply tab
  intro j
  have ec : (matrixRows A).map (fun r => r.getD j.val 0) = List.ofFn (fun i => A i j) := by
    rw [matrixRows,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => entry (A i) j)
  rw [ec]
  exact dotRow_eq y _

theorem normalized_eq (N : ℕ) (u : Fin m → ℤ) :
    normalized N (List.ofFn u) = List.ofFn (roundRow N u) := by
  simp only [normalized,List.foldl_map,List.length_ofFn]
  rw [List.map_ofFn]
  rfl

theorem changeRows_eq (N : ℕ) (v : Fin m → ℤ) :
    changeRows N (List.ofFn v) = matrixRows (contract N v) := by
  simp only [changeRows,List.length_ofFn,matrixRows]
  refine tab fun i => tab fun j => ?_
  simp only [entry,contract,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,decide_eq_true_eq,Fin.ext_iff]
  split <;> simp

theorem move_eq (N : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (y a : Fin m → ℤ) :
    move N (pack A y) (List.ofFn a) =
      let v := roundRow N (A *ᵥ a)
      pack (contract N v * A) (y + v) := by
  simp only [move,pack,act_eq,normalized_eq,changeRows_eq,List.length_ofFn]
  let v := roundRow N (A *ᵥ a)
  apply Prod.ext
  · simp only [matrixRows,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact priceVec_eq A (contract N v i)
  · refine tab fun j => ?_
    rw [entry,entry]
    rfl

end RationalLP.Strict
