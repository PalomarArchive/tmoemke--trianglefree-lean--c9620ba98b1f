-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchRelease

@[expose] public section

/-!
Prescribe any alternate assignment maximizing both before and after the
last motion. A lift maximizing on the positive side stays maximizing
at expiry. We can therefore orient its disappearing layers independently
of the choices made for the current assignment.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {g : Finset (Port n m)}
    {U B : Assignment n m} {d : Port n m → ℝ} {l : ℝ}

theorem LiveSegment.keep_other (seg : Z.LiveSegment d l)
    (last : ∀ v, MaxWord (Z.S v) (shift Z.G (Z.along d l) v) (U v))
    (top : ∀ v, MaxWord (D v) (Z.paid v) (B v)) (eq : Z.B.project B = U) :
    ∀ v, MaxWord (D v) ((Z.refresh (seg.keep l seg.positive.le le_rfl)).paid v) (B v) := by
  intro v
  have full := ((Z.payment.fiber v).tight (top v)).2
  have proj : Z.B.f v (B v) = U v := congrFun eq v
  rw [proj] at full
  refine ⟨(top v).1,fun C hc =>
    (((Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.fiber v).bound C hc).trans ?_⟩
  have dom : Z.B.f v C ∈ Z.S v := by
    rw [Z.B.dom]
    exact Finset.mem_image_of_mem _ hc
  refine ((last v).2 _ dom).trans_eq ?_
  rw [Z.along_current,Z.along_paid,proj,motion,paid,← full]
  rfl

theorem Alternate.rows (alt : Z.Alternate g U) (funds : Z.FundedRows)
    {q} (act : Active Z.L Z.S Z.G q Z.A Z.c) (eq : Z.B.project B = U)
    (h) (hh : h ∈ Z.H) (ne : h ≠ g.image Z.B.frame.lab)
    (zero : (Z.refresh act).payment.fee h = 0) : ones B h = 1 := by
  by_cases live : ∃ j ∈ Z.L.groups, j.image Z.B.frame.lab = h
  · obtain ⟨j,hj,rfl⟩ := live
    rw [ones_eq_one]
    apply Z.B.frame.live_one hj
    change ∃! p, p ∈ j ∧ Z.B.project B p.1 p.2 = true
    rw [eq]
    exact alt.single _ hj (fun e => ne (by rw [e]))
  have off : ∀ j ∈ Z.L.groups, j.image Z.B.frame.lab ≠ h := fun j hj e => live ⟨_,hj,e⟩
  exact ((funds h hh).ne' ((Z.payment.fixed _ hh off).trans
      (((Z.refresh act).payment.fixed _ hh off).symm.trans zero))).elim

structure OtherLift (X Z : Position W D K) (g : Finset (Port n m))
    (U B : Assignment n m) : Prop where
  top : ∀ v, MaxWord (D v) (Z.paid v) (B v)
  before : Z.B.project B = U
  off : ∀ p ∈ g, X.B.project B p.1 p.2 = false
  single : ∀ j ∈ X.L.groups, j ≠ g → ∃! p, p ∈ j ∧ X.B.project B p.1 p.2 = true
  ordinary : ∀ p : Port n m, X.B.project B p.1 p.2 ≠ X.B.project B (X.L.wire p).1 (X.L.wire p).2 ↔
    U p.1 p.2 ≠ U (Z.L.wire p).1 (Z.L.wire p).2
  fixed : ∀ p : Port n m, U p.1 p.2 ≠ U (Z.L.wire p).1 (Z.L.wire p).2 →
    X.B.project B p.1 p.2 = U p.1 p.2

theorem Alternate.other (alt : Z.Alternate g U) : ∃ B, Z.OtherLift Z g U B := by
  have peak := alt.peak
  simp_rw [Z.B.dom] at peak
  choose B best eq _ using fun v => (Z.payment.fiber v).lift (peak v)
  have old : Z.B.project B = U := funext eq
  refine ⟨B,best,old,?_,?_,?_,?_⟩ <;> rw [old]
  · exact alt.zero
  · exact alt.single
  · exact fun _ => Iff.rfl
  exact fun _ _ => rfl

end TriangleFree.Search.Position
