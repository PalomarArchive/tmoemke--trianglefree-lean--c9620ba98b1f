-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualRows

@[expose] public section

/-! Upper bound in Appendix B. All scores and local laws take values in the
same ordered field. No joint law on assignments is needed. -/
namespace TriangleFree.Dual
variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def indicator (b : Bool) : K := if b then 1 else 0
def test (t : Test n m) (X : Word m) : K := (result t X).val
def rowScore (r : Row n m) : Table n m K :=
  fun v X => ∑ t ∈ r, if v = t.1 then test t X else 0

def eval (A : Assignment n m) (F : Table n m K) : K := ∑ v, F v (A v)
def avg (S : Domain n m) (μ : Table n m K) (v : Fin n) (f : Word m → K) : K :=
  ∑ X ∈ S v, μ v X * f X
def expect (S : Domain n m) (μ F : Table n m K) : K := ∑ v, avg S μ v (F v)
def mean (S : Domain n m) (μ : Table n m K) (p : Port n m) : K :=
  avg S μ p.1 (fun X => indicator (X p.2))

structure LocalLaw (W : Wires n m) (S : Domain n m) (μ : Table n m K) : Prop where
  nonneg : ∀ v, ∀ X ∈ S v, 0 ≤ μ v X
  unit : ∀ v, ∑ X ∈ S v, μ v X = 1
  agree : ∀ p, mean S μ (W.rev p) = mean S μ p

def Admissible (W : Wires n m) (S : Domain n m) (R : Family n m) (μ : Table n m K) : Prop :=
  LocalLaw W S μ ∧ ∀ r ∈ R, 1 ≤ expect S μ (rowScore r)

def point (A : Assignment n m) : Table n m K := fun v X => if X = A v then 1 else 0

variable {W : Wires n m} {S : Domain n m} {A : Assignment n m}
  {F G μ : Table n m K} {R : Family n m} {r : Row n m}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_row (A : Assignment n m) (r : Row n m) :
    eval A (rowScore r) = ∑ t ∈ r, (test t (A t.1) : K) := by
  unfold eval rowScore
  rw [Finset.sum_comm]
  simp

theorem row_valid (hr : IsRow W r) (ha : Agrees W A) :
    (1 : K) ≤ eval A (rowScore r) := by
  obtain ⟨t, ht, he⟩ := row_has_one hr ha
  rw [eval_row]
  have h := Finset.single_le_sum (f := fun u => (test u (A u.1) : K))
    (fun u _ => Nat.cast_nonneg _) ht
  simpa only [test, he, ZMod.val_one, Nat.cast_one] using h

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_point (ha : ∀ v, A v ∈ S v) (v : Fin n) (f : Word m → K) :
    avg S (point A) v f = f (A v) := by
  simp [avg, point, ite_mul, ha v]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expect_point (ha : ∀ v, A v ∈ S v) (F : Table n m K) :
    expect S (point A) F = eval A F := by
  simp only [expect, avg_point ha, eval]

theorem local_point (ha : Feasible W S A) : LocalLaw W S (point A : Table n m K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v X _
    unfold point
    split <;> simp
  · intro v
    simpa [avg] using (avg_point ha.1 v (fun _ => (1 : K)))
  · intro p
    simp only [mean, avg_point ha.1, ha.2 p]

theorem admissible_point (ha : Feasible W S A) (hr : ValidRows W R) :
    Admissible W S R (point A : Table n m K) := by
  refine ⟨local_point ha, fun r h => ?_⟩
  rw [expect_point ha.1]
  exact row_valid (hr.2 r h) ha.2

def priceScore (π : Port n m → K) : Table n m K :=
  fun v X => ∑ i, π (v,i) * indicator (X i)

/-- Includes adjustments frozen at earlier contractions. -/
theorem cancel_prices (law : LocalLaw W S μ) {π : Port n m → K}
    (anti : ∀ p, π (W.rev p) = -π p) : expect S μ (priceScore π) = 0 := by
  calc
    _ = ∑ p : Port n m, π p * mean S μ p := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      simp only [avg, priceScore, mean, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by
      refine Finset.sum_ninvolution W.rev ?_ ?_ (fun _ => Finset.mem_univ _) W.inv
      · intro p
        rw [law.agree, anti, neg_mul, add_neg_cancel]
      · intro p h he
        have hn := anti p
        rw [he] at hn
        exact h (by rw [show π p = 0 by linarith, zero_mul])

def priced (F : Table n m K) (R : Family n m) (π : Port n m → K)
    (fee : Row n m → K) : Table n m K :=
  fun v X => F v X + priceScore π v X + ∑ r ∈ R, fee r * rowScore r v X

theorem expect_priced (law : LocalLaw W S μ) (F : Table n m K) (R : Family n m)
    {π : Port n m → K} (anti : ∀ p, π (W.rev p) = -π p) (fee : Row n m → K) :
    expect S μ (priced F R π fee) =
      expect S μ F + ∑ r ∈ R, fee r * expect S μ (rowScore r) := by
  have hp := cancel_prices law anti
  unfold expect avg at hp ⊢
  simp only [priced, mul_add, Finset.sum_add_distrib, hp, add_zero, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := R)]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- After expanding hidden bits, local prices and the fees on all live
tests bound the original score pointwise by the adjusted gate maximum. -/
structure Certificate (W : Wires n m) (S : Domain n m) (F : Table n m K)
    (R : Family n m) where
  price : Port n m → K
  fee : Row n m → K
  cap : Fin n → K
  anti : ∀ p, price (W.rev p) = -price p
  nonneg : ∀ r ∈ R, 0 ≤ fee r
  localBound : ∀ v, ∀ X ∈ S v, priced F R price fee v X ≤ cap v

def bound (C : Certificate W S F R) : K := (∑ v, C.cap v) - ∑ r ∈ R, C.fee r

structure Tight (C : Certificate W S F R) (A : Assignment n m) : Prop where
  feasible : Feasible W S A
  rows : ∀ r ∈ R, eval A (rowScore r) = (1 : K)
  gates : ∀ v, priced F R C.price C.fee v (A v) = C.cap v

theorem charged_bound (C : Certificate W S F R) (law : LocalLaw W S μ) :
    expect S μ F + ∑ r ∈ R, C.fee r * (expect S μ (rowScore r) - 1) ≤ bound C := by
  have h : expect S μ (priced F R C.price C.fee) ≤ ∑ v, C.cap v := by
    refine Finset.sum_le_sum fun v _ => ?_
    calc
      _ ≤ ∑ X ∈ S v, μ v X * C.cap v := Finset.sum_le_sum fun X hX =>
        mul_le_mul_of_nonneg_left (C.localBound v X hX) (law.nonneg v X hX)
      _ = _ := by rw [← Finset.sum_mul, law.unit, one_mul]
  rw [expect_priced law F R C.anti] at h
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, bound, ← add_sub_assoc]
  exact sub_le_sub h le_rfl

theorem weak_duality (C : Certificate W S F R) (ok : Admissible W S R μ) :
    expect S μ F ≤ bound C := by
  exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun r hr =>
    mul_nonneg (C.nonneg r hr) (sub_nonneg.mpr (ok.2 r hr)))) (charged_bound C ok.1)

theorem tight_value {C : Certificate W S F R} (ha : Tight C A) :
    eval A F = bound C := by
  have h := expect_priced (local_point ha.feasible) F R C.anti C.fee
  simp only [expect_point ha.feasible.1] at h
  have left : eval A (priced F R C.price C.fee) = ∑ v, C.cap v :=
    Finset.sum_congr rfl fun v _ => ha.gates v
  have right : ∑ r ∈ R, C.fee r * eval A (rowScore r) = ∑ r ∈ R, C.fee r :=
    Finset.sum_congr rfl fun r hr => by rw [ha.rows r hr, mul_one]
  rw [left, right] at h
  exact eq_sub_iff_add_eq.mpr h.symm

def Exact (W : Wires n m) (S : Domain n m) (F : Table n m K) (R : Family n m)
    (A : Assignment n m) : Prop :=
  ValidRows W R ∧ Feasible W S A ∧ ∀ μ, Admissible W S R μ → expect S μ F ≤ eval A F

theorem tight_bound (rows : ValidRows W R) {C : Certificate W S F R} (ha : Tight C A) :
    Exact W S F R A :=
  ⟨rows, ha.feasible, fun _ h => (weak_duality C h).trans_eq (tight_value ha).symm⟩

theorem Exact.optimal (exact : Exact W S F R A) {B : Assignment n m} (hb : Feasible W S B) :
    eval B F ≤ eval A F := by
  simpa only [expect_point hb.1] using exact.2.2 _ (admissible_point hb exact.1)

end TriangleFree.Dual
