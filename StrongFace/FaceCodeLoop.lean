-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCode

/-!
# Compiling both loops to finite array programs

Each pass contains a single copy of the remaining passes. Each pivot
contains a single copy of the remaining pivots. A branch that terminates
early returns its current answer. This prevents exponential code expansion.
-/
@[expose] public section
namespace StrongFace.Code

structure Parts (m : ℕ) where
  readPrice : Code m (Mat m) (Option (Z m))
  price : Code m (Z m × Z m) (Z m)
  scanAll : Code m (Mask m × Mask m × Cofactors m × Z m × Z m × Z m) (Option (Fin m × Z m))
  replace : Code m (Cofactors m × Fin m × Z m) (Cofactors m)
  shrink : Code m (Cofactors m × Mat m × Mask m × Z m) (Z m)
  reprice : Code m (Cofactors m × Mat m × Mask m × Mat m) (Mat m)

variable {m : ℕ} (a : Parts m) (O : Z m → Z m) (g : Z m → Bool)

structure Implements : Prop where
  readPrice : ∀ C, eval O g a.readPrice C = observe g C (scale m)
  price : ∀ b p, eval O g a.price (b,p) = pack (budget m) b p
  scanAll : ∀ J I c p x b, eval O g a.scanAll (J,I,c,p,x,b) =
    fastScan J I c p x (probe m I.card)
      (fun j s => O (pack (budget m) b (test p (c.v j) (probe m I.card) s)))
  replace : ∀ c j d, eval O g a.replace (c,j,d) = advance c j d
  shrink : ∀ c M I p, eval O g a.shrink (c,M,I,p) = fastCut c M I p
  reprice : ∀ c M I C, eval O g a.reprice (c,M,I,C) = fastTransform c M I C

namespace Loops

abbrev Outer (m : ℕ) := Mask m × Z m × Mat m
abbrev Anchor (m : ℕ) := Mask m × Z m × Z m × Z m
abbrev Basis (m : ℕ) := Mask m × Mat m × Cofactors m
abbrev Inner (m : ℕ) := Anchor m × Basis m

def diff (m : ℕ) : Code m (Z m × Z m) (Z m) :=
  .tab (.seq (.both (.seq (.both (.seq .left .left) .right) .get)
    (.seq (.both (.seq .left .right) .right) .get)) .sub)

def setRow (m : ℕ) : Code m (Mat m × Fin m × Z m) (Mat m) :=
  .seq (.tab (.branch (.seq (.both .right (.seq .left (.seq .right .left))) .eqIx)
    (.seq .left (.seq .right .right))
    (.seq (.both (.seq .left (.seq .left .rows)) .right) .get))) .asMat

theorem setRow_eval (M : Mat m) (j : Fin m) (d : Z m) :
    eval O g (setRow m) (M,j,d) = M.updateRow j d := by
  apply Matrix.ext
  intro i l
  simp only [setRow,eval,Matrix.of_apply]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

def check : Code m (Inner m) (Option (Fin m × Z m)) :=
  .seq (.both (.seq .left .left) (.both (.seq .right .left)
    (.both (.seq .right (.seq .right .right))
      (.both (.seq .left (.seq .right .left))
        (.both (.seq .left (.seq .right (.seq .right .left)))
          (.seq .left (.seq .right (.seq .right .right)))))))) a.scanAll

def insertRow : Code m (Inner m × Fin m × Z m) (Inner m) :=
  let anchor : Code m (Inner m × Fin m × Z m) (Anchor m) := .seq .left .left
  let old : Code m (Inner m × Fin m × Z m) (Basis m) := .seq .left .right
  let j : Code m (Inner m × Fin m × Z m) (Fin m) := .seq .right .left
  let row : Code m (Inner m × Fin m × Z m) (Fin m × Z m) :=
    .both j (.seq (.both (.seq .right .right)
      (.seq anchor (.seq .right (.seq .right .left)))) (diff m))
  .both anchor (.both (.seq (.both j (.seq old .left)) .mark)
    (.both (.seq (.both (.seq old (.seq .right .left)) row) (setRow m))
      (.seq (.both (.seq old (.seq .right .right)) row) a.replace)))

def inner : ℕ → Code m (Inner m) (Basis m)
  | 0 => .right
  | k+1 => .byOpt (check a) .right (.seq (insertRow a) (inner k))

def boot : Code m (Outer m × Z m) (Inner m) :=
  let b : Code m (Outer m × Z m) (Z m) := .seq .left (.seq .right .left)
  .both (.both (.seq .left .left)
    (.both .right (.both (.seq (.seq (.both b .right) a.price) .ask) b)))
      (.both .nilMask (.both .eye .initCof))

def update : Code m ((Outer m × Z m) × Basis m) (Outer m) :=
  let old : Code m ((Outer m × Z m) × Basis m) (Z m × Mat m) := .seq .left (.seq .left .right)
  let mask : Code m ((Outer m × Z m) × Basis m) (Mask m) := .seq .right .left
  let data : Code m ((Outer m × Z m) × Basis m) (Mat m × Cofactors m) :=
    .seq .right .right
  .both mask (.both
    (.seq (.both (.seq old .left) (.seq (.both (.seq data .right)
      (.both (.seq data .left) (.both mask (.seq .left .right)))) a.shrink)) a.price)
    (.seq (.both (.seq data .right)
      (.both (.seq data .left) (.both mask (.seq old .right)))) a.reprice))

def outer : ℕ → Code m (Outer m) (Z m)
  | 0 => .seq .right .left
  | k+1 => .byOpt (.seq (.seq .right .right) a.readPrice) (.seq .right .left)
    (.seq (.both .copy (.seq (boot a) (inner a (m+1)))) (.seq (update a) (outer k)))

def program : Code m Unit (Z m) :=
  .seq (.both .allMask (.both (.tab .z0) .eye)) (outer a m)

variable {a O g}
variable (ok : Implements a O g)
include ok

theorem insertRow_eval (J I : Mask m) (p x b : Z m) (M : Mat m) (c : Cofactors m)
    (j : Fin m) (y : Z m) :
    eval O g (insertRow a) (((J,p,x,b),I,M,c),j,y) =
      ((J,p,x,b),insert j I,M.updateRow j (y-x),advance c j (y-x)) := by
  simp only [insertRow,eval,diff,setRow_eval,ok.replace]
  rfl

theorem inner_eval (J I : Mask m) (p x b : Z m) (M : Mat m) (c : Cofactors m)
    (k : ℕ) (f : Mask m → Mat m → Cofactors m → Plan m)
    (read : ReaderFn m) :
    (grow J b p x f k I M c).run O read =
      let u := eval O g (inner a k) ((J,p,x,b),I,M,c)
      (f u.1 u.2.1 u.2.2).run O read := by
  induction k generalizing I M c with
  | zero => rfl
  | succ k ih =>
    rw [grow,inner]
    simp only [eval, Plan.run, cache_eq, check, ok.scanAll]
    cases fastScan J I c p x (probe m I.card)
      (fun j s => O (pack (budget m) b (test p (c.v j) (probe m I.card) s))) with
    | none => rfl
    | some z =>
      obtain ⟨j,y⟩ := z
      simp only [freeze_eq, freezeMat_eq, insertRow_eval ok]
      exact ih _ _ _

theorem outer_eval (J : Mask m) (b : Z m) (C : Mat m) (k : ℕ) :
    eval O g (outer a k) (J,b,C) = (loop k J b C).run O (fun M => observe g M (scale m)) := by
  induction k generalizing J b C with
  | zero => rfl
  | succ k ih =>
    rw [outer,loop]
    simp only [eval, Plan.run, ok.readPrice]
    cases observe g C (scale m) with
    | none => rfl
    | some p =>
      simp only [Plan.run,freeze_eq,boot,eval,ok.price]
      rw [inner_eval ok]
      simp only [freezeMat_eq]
      generalize eval O g (inner a (m+1)) _ = r
      obtain ⟨I,M,c⟩ := r
      simp only [update,eval,ok.shrink,ok.price,ok.reprice,ih]

theorem program_eval :
    eval O g (program a) () = exposeWith O g := by
  have he (p : Plan m) : p.realize.run O g = p.run O (fun C => observe g C (scale m)) := by
    induction p with
    | done => rfl
    | ask r k ih => rw [Plan.realize, Mixed.run, Plan.run]; exact ih _
    | batch r k ih => rw [Plan.realize, Mixed.run, Plan.run]; exact ih _
    | measure C k ih => rw [Plan.realize, Mixed.run_follow, Plan.run]; exact ih _
  rw [exposeWith,controller,he]
  exact outer_eval ok _ _ _ _

omit ok in
theorem inner_size (a : Parts m) (k : ℕ) :
    (inner a k).size = 1 + k * ((check a).size + (insertRow a).size + 3) := by
  induction k with
  | zero => simp [inner, size]
  | succ k ih =>
    rw [inner]
    simp only [size, ih]
    ring

omit ok in
theorem outer_size (a : Parts m) (k : ℕ) :
    (outer a k).size = 3 + k * (a.readPrice.size + (boot a).size +
      (inner a (m+1)).size + (update a).size + 13) := by
  induction k with
  | zero => simp [outer, size]
  | succ k ih =>
    rw [outer]
    simp only [size, ih]
    ring

omit ok in
theorem program_size (a : Parts m) :
    (program a).size = 9 + m * (217 + a.readPrice.size + 2 * a.price.size +
      (m+1) * (a.scanAll.size + a.replace.size) + a.shrink.size + a.reprice.size +
      176 * m + 61 * m^2) := by
  simp only [program, outer_size, inner_size, size, check, boot, update,
    insertRow, setRow, diff]
  ring

end Loops
end StrongFace.Code
