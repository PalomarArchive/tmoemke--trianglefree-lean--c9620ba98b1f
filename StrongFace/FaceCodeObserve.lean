-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCode

/-!
# Compiling the normalized rounding phase

Neither the matrix nor the input sign oracle is available at code
generation time. The scan order and number of binary digits depend only
on the dimension. The maximum, each digit prefix, and the sign of a row
are computed once and shared. The proof of agreement is pointwise for
every Boolean oracle, including inconsistent answers.
-/

@[expose] public section
namespace StrongFace.Code

variable {m : ℕ}

namespace Observation

def item : Code m (Mat m × Fin m) (Z m) :=
  .seq (.both (.seq .left .rows) .right) .get

def negate : Code m (Z m) (Z m) :=
  .tab (.seq .get .neg)

def diff : Code m (Z m × Z m) (Z m) :=
  .tab (.seq (.both
    (.seq (.both (.seq .left .left) .right) .get)
    (.seq (.both (.seq .left .right) .right) .get)) .sub)

def times : Code m (ℤ × Z m) (Z m) :=
  .tab (.seq (.both (.seq .left .left)
    (.seq (.both (.seq .left .right) .right) .get)) .mul)

def magnitude : Code m (Z m) (Z m) :=
  .branch .sign .copy negate

def winner : Code m (Z m × Z m) (Z m) :=
  .branch (.seq diff .sign) .left .right

def largest : List (Fin m) → Code m (Mat m) (Z m)
  | [] => .tab .z0
  | i :: is => .seq (.both (largest is)
    (.seq (.both .copy (.index i)) (.seq item magnitude))) winner

def inc : Code m ℤ ℤ := .seq (.both .copy .z1) .add

def double : Code m ℤ ℤ := .seq (.both .copy .copy) .add

def twiceScale : Code m (Z m × Z m) (Z m × Z m) :=
  .both (.seq (.both (.seq (.both .z1 .z1) .add) .left) times) .right

/-- Input ((H,a),j) with j twice the prefix already found. -/
def nextBit : Code m ((Z m × Z m) × ℤ) ℤ :=
  .branch (.seq (.seq (.both (.seq .left .right)
    (.seq (.both (.seq .right inc) (.seq .left .left)) times)) diff) .sign)
    (.seq .right inc) .right

def digits (m : ℕ) : ℕ → Code m (Z m × Z m) ℤ
  | 0 => .z0
  | k+1 => .seq (.both .copy (.seq (.seq twiceScale (digits m k)) double)) nextBit

/-- Input ((H,x),b) with b the sign-oracle answer on x. -/
def digitArgs : Code m ((Z m × Z m) × Bool) (Z m × Z m) :=
  .both (.seq .left .left) (.seq (.both .L
    (.branch .right (.seq .left .right) (.seq (.seq .left .right) negate))) times)

def one (m : ℕ) : Code m (Z m × Z m) ℤ :=
  .seq (.both .copy (.seq .right .sign))
    (.seq (.both .right (.seq digitArgs (digits m ((scale m).natAbs.log2+1))))
      (.branch .left .right (.seq .right .neg)))

def table (m : ℕ) : Code m (Mat m × Z m) (Z m) :=
  .tab (.seq (.both (.seq .left .right)
    (.seq (.both (.seq .left .left) .right) item)) (one m))

def finish (m : ℕ) : Code m (Mat m × Z m) (Option (Z m)) :=
  .branch (.seq (.seq .right negate) .sign) .putNone (.seq (table m) .putSome)

end Observation

/-- Compile all sign queries needed for a single rounded price vector. -/
def measure (m : ℕ) : Code m (Mat m) (Option (Z m)) :=
  .seq (.both .copy (Observation.largest (List.ofFn id))) (Observation.finish m)

namespace Observation
variable (O : Z m → Z m) (g : Z m → Bool)

theorem eval_negate (x : Z m) : eval O g negate x = -x := rfl

theorem eval_largest (is : List (Fin m)) (C : Mat m) :
    eval O g (largest is) C = SignPlan.run g (Observe.largest C is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [largest, Observe.largest, SignPlan.run_bind, SignPlan.run_bind]
    simp only [winner, magnitude, item, diff, negate, eval, ih]
    rfl

theorem eval_digits (k : ℕ) (H a : Z m) :
    eval O g (digits m k) (H,a) = SignPlan.run g (Observe.digits k H a) := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    rw [digits, Observe.digits, SignPlan.run_bind]
    simp only [twiceScale, times, nextBit, inc, double, diff, eval, ih,
      SignPlan.run, two_mul]
    rfl

theorem eval_one (H x : Z m) :
    eval O g (one m) (H,x) = SignPlan.run g (Observe.one H (scale m) x) := by
  rw [Observe.one, SignPlan.run, SignPlan.run_bind, SignPlan.run]
  simp only [one, digitArgs, times, negate, eval, eval_digits]
  rfl

theorem eval_table (C : Mat m) (H : Z m) :
    eval O g (table m) (C,H) =
      SignPlan.run g (Observe.collect (fun i => Observe.one H (scale m) (C i)) (List.ofFn id)) := by
  funext i
  have hi : i ∈ List.ofFn (id : Fin m → Fin m) := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [Observe.collect_spec _ _ _ hi]
  exact eval_one O g H (C i)

end Observation

theorem eval_measure (O : Z m → Z m) (g : Z m → Bool) (C : Mat m) :
    eval O g (measure m) C = observe g C (scale m) := by
  rw [measure, observe, observePlan, SignPlan.run_bind, SignPlan.run]
  simp only [Observation.finish, Observation.eval_negate, eval, Observation.eval_largest,
    Observation.eval_table]
  split
  · rfl
  · rw [SignPlan.run_bind]
    rfl


namespace Observation

theorem largest_size (is : List (Fin m)) :
    size (largest is) = 2*m+1 + is.length*(22*m+24) := by
  induction is with
  | nil => simp only [largest, size, List.length_nil]; ring
  | cons i is ih =>
    simp only [largest, size, item, magnitude, winner, negate, diff, List.length_cons, ih]
    ring

theorem digits_size (m k : ℕ) :
    size (digits m k) = 1 + k*(46*m+51) := by
  induction k with
  | zero => simp [digits, size]
  | succ k ih =>
    simp only [digits, size, twiceScale, times, nextBit, inc, double, diff, ih]
    ring

theorem one_size (m : ℕ) :
    size (one m) = 18*m+35 + ((scale m).natAbs.log2+1)*(46*m+51) := by
  simp only [one, digitArgs, times, negate, size, digits_size]
  ring

theorem table_size (m : ℕ) :
    size (table m) = m*(18*m+54 + ((scale m).natAbs.log2+1)*(46*m+51))+1 := by
  simp only [table, item, size, one_size]
  ring

end Observation

/-- All array elements and both arms of every branch are counted. -/
theorem size_measure (m : ℕ) :
    size (measure m) = 14 + m*(40*m+84 + ((m+2)^2*(6*m+4)+1)*(46*m+51)) := by
  simp only [measure, Observation.finish, Observation.negate, size, Observation.largest_size,
    List.length_ofFn, Observation.table_size, scale_log]
  ring

end StrongFace.Code
