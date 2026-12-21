-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCode

/-!
# Integer circuits for packed objectives and signed perturbation tests

Each slot constructs a test vector and makes one optimizer call. Both
the vector and the answer are stored before comparing scores. The scan
stops at the first successful test, with no second call to recover the
point that witnessed success.
-/
@[expose] public section
namespace StrongFace.Code

variable {m : ℕ}

def packed (m : ℕ) : Code m (Z m × Z m) (Z m) :=
  .tab (.seq (.both
    (.seq (.both .radix (.seq (.both (.seq .left .left) .right) .get)) .mul)
    (.seq (.both (.seq .left .right) .right) .get)) .add)

theorem eval_packed (O : Z m → Z m) (g : Z m → Bool) (b p : Z m) :
    eval O g (packed m) (b,p) = pack (budget m) b p := by
  simp only [packed, eval]
  rfl

theorem size_packed (m : ℕ) : size (packed m) = m*22+1 := by
  simp only [packed, size]

abbrev scInput (m : ℕ) := Mask m × Mask m × Cofactors m × Z m × Z m × Z m
abbrev scOut (m : ℕ) := Option (Fin m × Z m)

def scJ (m : ℕ) : Code m (scInput m) (Mask m) := .left
def scI (m : ℕ) : Code m (scInput m) (Mask m) := .seq .right .left
def scC (m : ℕ) : Code m (scInput m) (Cofactors m) := .seq .right (.seq .right .left)
def scP (m : ℕ) : Code m (scInput m) (Z m) :=
  .seq .right (.seq .right (.seq .right .left))
def scX (m : ℕ) : Code m (scInput m) (Z m) :=
  .seq .right (.seq .right (.seq .right (.seq .right .left)))
def scB (m : ℕ) : Code m (scInput m) (Z m) :=
  .seq .right (.seq .right (.seq .right (.seq .right .right)))

/-- The mask size selects the probe scale. -/
def scTest (j : Fin m) (s : Bool) : Code m (scInput m) (Z m) :=
  let v : Code m (scInput m) (Z m) :=
    .seq (.both (.seq (scC m) (.seq .fromCof .right)) (.index j)) .get
  let a : Code m (scInput m) ℤ :=
    .seq (.seq (scI m) .probeAt) (.branch (.bit s) .copy .neg)
  .tab (.seq (.both
    (.seq (.both (.seq .left (scP m)) .right) .get)
    (.seq (.both (.seq .left a) (.seq (.both (.seq .left v) .right) .get)) .mul)) .add)

theorem eval_scTest (O : Z m → Z m) (g : Z m → Bool) (j : Fin m) (s : Bool)
    (J I : Mask m) (c : Cofactors m) (p x b : Z m) :
    eval O g (scTest j s) (J,I,c,p,x,b) = test p (c.v j) (probe m I.card) s := by
  simp only [scTest, scI, scC, scP, eval]
  rfl

theorem size_scTest (j : Fin m) (s : Bool) : size (scTest j s) = m*51+1 := by
  simp only [scTest, scI, scC, scP, size]

/-- Collect the test vector and its optimizer reply next to the original input. -/
def scRequest (j : Fin m) (s : Bool) :
    Code m (scInput m) ((scInput m × Z m) × Z m) :=
  .seq (.both .copy (scTest j s))
    (.both .copy (.seq (.both (.seq .left (scB m)) .right) (.seq (packed m) .ask)))

def scCheck (j : Fin m) : Code m ((scInput m × Z m) × Z m) (scOut m) :=
  let mem : Code m (scInput m) Bool :=
    .seq (.both (.seq (.both (.index j) (scJ m)) .member)
      (.seq (.seq (.both (.index j) (scI m)) .member) .inv)) .conj
  let xScore : Code m (scInput m × Z m) ℤ :=
    .seq (.both .right (.seq .left (scX m))) .dot
  let yScore : Code m ((scInput m × Z m) × Z m) ℤ :=
    .seq (.both (.seq .left .right) .right) .dot
  .branch (.seq (.both (.seq .left (.seq .left mem))
    (.seq (.both (.seq .left xScore) yScore) .lt)) .conj)
    (.seq (.both (.index j) .right) .putSome) .putNone

def scSlot (j : Fin m) (s : Bool) : Code m (scInput m) (scOut m) :=
  .seq (scRequest j s) (scCheck j)

theorem eval_scSlot (O : Z m → Z m) (g : Z m → Bool) (j : Fin m) (s : Bool)
    (J I : Mask m) (c : Cofactors m) (p x b : Z m) :
    eval O g (scSlot j s) (J,I,c,p,x,b) =
      let r := test p (c.v j) (probe m I.card) s
      let y := O (pack (budget m) b r)
      if j ∈ J ∧ j ∉ I ∧ r ⬝ᵥ x < r ⬝ᵥ y then some (j,y) else none := by
  simp only [scSlot, scRequest, scCheck, scB, scX, scJ, scI, eval,
    eval_scTest, eval_packed, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]

theorem size_scSlot (j : Fin m) (s : Bool) : size (scSlot j s) = m*73+82 := by
  simp only [scSlot, scRequest, scCheck, scB, scX, scJ, scI, size, size_scTest, size_packed]
  ring

def scList : List (Fin m × Bool) → Code m (scInput m) (scOut m)
  | [] => .putNone
  | (j,s) :: tail =>
    .byOpt (scSlot j s) (scList tail) (.seq .right .putSome)

theorem eval_scList (O : Z m → Z m) (g : Z m → Bool) (J I : Mask m) (c : Cofactors m)
    (p x b : Z m) (slots : List (Fin m × Bool)) :
    eval O g (scList slots) (J,I,c,p,x,b) =
      let B := probe m I.card
      let ans := fun j s => O (pack (budget m) b (test p (c.v j) B s))
      let improving := slots.find? (fun ⟨j,s⟩ =>
        let r := test p (c.v j) B s
        decide (j ∈ J ∧ j ∉ I ∧ r ⬝ᵥ x < r ⬝ᵥ ans j s))
      improving.map (fun ⟨j,s⟩ => (j,ans j s)) := by
  induction slots with
  | nil => simp only [scList, eval, List.find?_nil, Option.map_none]
  | cons a tail ih =>
    obtain ⟨j,s⟩ := a
    simp only [scList, eval, eval_scSlot, List.find?_cons]
    let r := test p (c.v j) (probe m I.card) s
    by_cases h : j ∈ J ∧ j ∉ I ∧ r ⬝ᵥ x < r ⬝ᵥ O (pack (budget m) b r)
    · rw [ite_eq_left h, decide_eq_true h]
      rfl
    · rw [ite_eq_right h, decide_eq_false h]
      exact ih

theorem size_scList (slots : List (Fin m × Bool)) :
    size (scList slots) = slots.length * (m*73+86)+1 := by
  induction slots with
  | nil => simp [scList, size]
  | cons a tail ih =>
    obtain ⟨j,s⟩ := a
    simp only [scList, size, size_scSlot, ih, List.length_cons]
    ring

def probeScan (m : ℕ) :
    Code m (Mask m × Mask m × Cofactors m × Z m × Z m × Z m) (Option (Fin m × Z m)) :=
  scList ((List.finRange m).flatMap (fun j => [(j,false),(j,true)]))

theorem eval_probeScan (O : Z m → Z m) (g : Z m → Bool) (J I : Mask m)
    (c : Cofactors m) (p x b : Z m) :
    eval O g (probeScan m) (J,I,c,p,x,b) =
      fastScan J I c p x (probe m I.card)
        (fun j s => O (pack (budget m) b (test p (c.v j) (probe m I.card) s))) := by
  exact eval_scList O g J I c p x b _

theorem size_probeScan (m : ℕ) :
    size (probeScan m) = 2*m * (m*73+86)+1 := by
  have h (xs : List (Fin m)) :
      (xs.flatMap (fun j => [(j,false),(j,true)])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [probeScan, size_scList, h, List.length_finRange]

end StrongFace.Code
