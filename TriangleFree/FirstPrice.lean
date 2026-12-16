-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FirstProjection
public import TriangleFree.FirstRow

@[expose] public section

/-!
The initial prices are frozen in the table before the projection. Further
prices on untouched arguments and the common fee on the marks are ordinary
linear prices on the projected word. Every optimal lift on that fiber
therefore attains the full local score of the surviving history.
-/
namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} (C : Trace W.rev k) (A : Assignment n m)
    (same : C.AtGates) (S : Domain n m) (G : Table n m ℝ)
    (π σ : Port n m → ℝ) (fee : ℝ)

/-- The mark of a visit occupies its left port. -/
noncomputable def firstPrice (v : Fin n) : Prices ℝ m :=
  fun a => σ (v,a) + ∑ i, if (v,a) = C.left i then fee else 0

private theorem regroup (a b x y : Bool) :
    xor (xor a x) (xor b y) = xor (xor a b) (xor x y) := by
  revert a b x y
  decide

theorem first_read_project (Y : Assignment n m) (i : Fin k) :
    readTest Y (C.newMark A i) =
      if C.firstProject A same Y (C.left i).1 (C.left i).2 then 1 else 0 := by
  change result (C.newMark A i) (Y (C.left i).1) = _
  rw [C.mark_result A same, regroup, firstProject, (C.first_simultaneous A same _ i).1]

theorem first_exterior
    (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0) (v : Fin n) (X : Word m) :
    priceScore σ v (C.firstProj A same v X) = priceScore σ v X := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : σ (v,a) = 0
  · rw [h, zero_mul, zero_mul]
  have out (i : Fin k) : (v,a) ≠ C.left i ∧ (v,a) ≠ C.right i :=
    ⟨fun e => h (e ▸ (hzero i).1), fun e => h (e ▸ (hzero i).2)⟩
  have eq : C.firstProj A same v X a = X a :=
    C.first_project_outside A same (fun _ => X) (v,a) out
  rw [eq]

theorem first_payment (v : Fin n) (U : Word m) :
    pay (C.firstPrice σ fee v) U = priceScore σ v U +
      fee * ∑ i, if v = (C.left i).1 then asScalar (U (C.left i).2) else 0 := by
  simp only [pay, firstPrice, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have split (a : Fin m) : (v,a) = C.left i ↔ v = (C.left i).1 ∧ a = (C.left i).2 :=
    Prod.ext_iff
  by_cases hv : v = (C.left i).1
  · simp only [split]
    simp [hv, ite_mul]
  · simp [split, hv]

theorem first_pay_project
    (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0) (v : Fin n) (X : Word m) :
    pay (C.firstPrice σ fee v) (C.firstProj A same v X) =
      priceScore σ v X + fee * rowScore (C.markSet A) v X := by
  rw [C.first_payment, C.first_exterior A same σ hzero, C.first_score_xor A same]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · next hv =>
      subst v
      rw [(C.first_simultaneous A same X i).1, regroup]
  · rfl

theorem first_priced
    (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0) (v : Fin n) (X : Word m) :
    priced G {C.markSet A} (π + σ) (fun _ => fee) v X =
      priced G ∅ π 0 v X + pay (C.firstPrice σ fee v) (C.firstProj A same v X) := by
  rw [C.first_pay_project A same σ fee hzero]
  simp only [priced, priceScore, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    Finset.sum_singleton, Finset.sum_empty, add_zero, add_assoc]

/-- Every projected value is an attained maximum over the original
fiber, including the prices of the new row. -/
theorem first_priced_fiber
    (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0) (v : Fin n) :
    FiberMax (S v) (priced G {C.markSet A} (π + σ) (fun _ => fee) v)
      (C.firstProj A same v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v)) := by
  have hf := C.first_fiber A same S (priced G ∅ π 0) v
  constructor
  · intro X hx
    rw [C.first_priced A same G π σ fee hzero]
    exact add_le_add_left (hf.bound X hx) _
  intro U hu
  obtain ⟨X,hx,rfl,eq⟩ := hf.attained U hu
  refine ⟨X,hx,rfl,?_⟩
  rw [C.first_priced A same G π σ fee hzero, eq]
  rfl

theorem first_priced_lift
    (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0)
    (v : Fin n) (X : Word m) (hx : X ∈ S v)
    (lift : priced G ∅ π 0 v X =
      C.firstScore A same S (priced G ∅ π 0) v (C.firstProj A same v X))
    (optimal : MaxWord (C.firstDomain A same S v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v))
      (C.firstProj A same v X)) :
    MaxWord (S v) (priced G {C.markSet A} (π + σ) (fun _ => fee) v) X := by
  refine ⟨hx, fun Y hy => ?_⟩
  have hf := C.first_priced_fiber A same S G π σ fee hzero v
  apply (hf.bound Y hy).trans
  apply (optimal.2 _ (Finset.mem_image_of_mem _ hy)).trans
  rw [C.first_priced A same G π σ fee hzero, lift]
  exact le_rfl

theorem first_one (Y : Assignment n m)
    (marks : ∃! i, C.firstProject A same Y (C.left i).1 (C.left i).2 = true) :
    ∃ t ∈ C.markSet A, readTest Y t = 1 ∧
      ∀ u ∈ C.markSet A, u ≠ t → readTest Y u = 0 := by
  obtain ⟨i,hi,uniq⟩ := marks
  refine ⟨C.newMark A i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
  · rw [C.first_read_project A same, ite_eq_left hi]
  intro u hu ne
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  rw [C.first_read_project A same, ite_eq_right (fun h => ne (congrArg (C.newMark A) (uniq j h)))]

variable (one : C.Single A) (anti : ∀ p, π (W.rev p) = -π p)
    (skew : ∀ p, σ (W.rev p) = -σ p)
    (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0)
    (nonneg : 0 ≤ fee) (Y : Assignment n m) (feasible : Feasible W S Y)
    (marks : ∃! i, C.firstProject A same Y (C.left i).1 (C.left i).2 = true)
    (lift : ∀ v, priced G ∅ π 0 v (Y v) =
      C.firstScore A same S (priced G ∅ π 0) v (C.firstProject A same Y v))
    (optimal : ∀ v, MaxWord (C.firstDomain A same S v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v))
      (C.firstProject A same Y v))

/-- The gatewise lifts give a terminal history when they agree and use
exactly one mark. The visible tests and the row are those of the trace. -/
noncomputable def firstTerminal : Terminal W S G where
  rows := {C.markSet A}
  visible := C.visible A
  history := C.first_history A same one
  adjustment := π + σ
  skew p := by simp only [Pi.add_apply, anti, skew, neg_add]
  charge _ := fee
  positive _ _ := nonneg
  assignment := Y
  agrees := feasible.2
  one r hr := (Finset.mem_singleton.mp hr).symm ▸ C.first_one A same Y marks
  localMax v := C.first_priced_lift A same S G π σ fee hzero v (Y v)
    (feasible.1 v) (lift v) (optimal v)

include same π σ fee one anti skew hzero nonneg feasible marks lift optimal in
theorem first_exact : Exact W S G {C.markSet A} Y :=
  (C.firstTerminal A same S G π σ fee one anti skew hzero nonneg Y feasible marks
    lift optimal).optimal

end TriangleFree.CycleOdd.Trace
