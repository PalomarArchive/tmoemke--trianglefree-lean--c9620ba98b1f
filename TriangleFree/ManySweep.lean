-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ManyRates
public import TriangleFree.FirstSweep

@[expose] public section

/-!
Repeated price steps after the first contraction. A port reached
from several roots gets the same rate as a port reached only once.
All turns used to reach further ports consequently have rate zero.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual
open scoped Classical

noncomputable section

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {G : Table n m ℝ}
    {D : Finset (Port n m)} (B : FirstCycle W S G D) (H : Table n m ℝ)

/-- The retired coordinates are fixed in the entire projected domain.
This applies to a turn first appearing at the end of the price step. -/
theorem many_retired (i : Fin B.k) (q : Port n m) :
    ¬ Link B.dom H B.current (B.C.right i) q := by
  rintro ⟨_,e⟩
  obtain ⟨X,_,eq⟩ := Finset.mem_image.mp e.2.1
  have erased : B.C.firstProj B.word B.same (B.C.right i).1 X (B.C.right i).2 = false :=
    B.C.first_project_erased B.word B.same (fun _ => X) i
  rw [eq] at erased
  have hv : B.current (B.C.right i).1 (B.C.right i).2 = false :=
    B.C.first_project_erased B.word B.same B.word i
  simp [flip,hv] at erased

def manyOrdinary (p : Port n m) : ℝ :=
  if B.outside p then B.unionSlope H p * directionSign (B.current p.1) p.2 else 0

theorem many_zero (i : Fin B.k) :
    B.manyOrdinary H (B.C.left i) = 0 ∧ B.manyOrdinary H (B.C.right i) = 0 := by
  have hl : ¬ B.outside (B.C.left i) := fun h => (h i).1 rfl
  have hr : ¬ B.outside (B.C.right i) := fun h => (h i).2 rfl
  simp [manyOrdinary,hl,hr]

theorem many_bad {p : Port n m} (bad : ¬ aligned W B.current p) :
    B.manyOrdinary H p = 0 := by
  by_cases off : B.outside p
  · simp [manyOrdinary,B.union_bad H off bad]
  simp [manyOrdinary,off]

theorem many_skew (clear : ¬ B.crossing H) (p : Port n m) :
    B.manyOrdinary H (W.rev p) = -B.manyOrdinary H p := by
  have pair : B.outside (W.rev p) ↔ B.outside p :=
    ⟨fun h => by simpa only [W.inv p] using B.outside_mate h,B.outside_mate⟩
  by_cases alignedHere : aligned W B.current p
  · by_cases off : B.outside p
    · have eq := B.union_pair H clear (p := p) ⟨off,alignedHere⟩
      unfold aligned at alignedHere
      simp only [manyOrdinary,pair,ite_eq_left off,eq,directionSign,alignedHere,neg_mul]
    simp [manyOrdinary,pair,off]
  have bad := mt (aligned_mate W B.current p).mp alignedHere
  rw [B.many_bad H bad,B.many_bad H alignedHere,neg_zero]

/-- Previous price changes have been included in H. We count the
additional charge in this step from zero. -/
def manySweep (clear : ¬ B.crossing H) : Sweep ℝ n m 1 where
  wires := W
  slot := B.slot
  ordinary := B.manyOrdinary H
  skew := B.many_skew H clear
  fee _ := 0
  speed _ := 1

variable (clear : ¬ B.crossing H)

theorem many_starts : (B.manySweep H clear).Starts := by
  simp [Sweep.Starts,manySweep]

theorem many_root : (B.manySweep H clear).Root B.current := by
  refine Or.inr ⟨?_,0,rfl,?_,fun q h => (h (Subsingleton.elim _ _)).elim⟩
  · intro p
    by_cases h : aligned W B.current p
    · exact Or.inr h
    · exact Or.inl (B.many_bad H h)
  · apply Finset.sum_eq_zero
    intro p _
    change (if B.slot p = some 0 then asScalar (B.current p.1 p.2) else (0 : ℝ)) = 0
    simp only [B.slot_iff]
    split
    · next h =>
      obtain ⟨i,rfl⟩ := h
      simp [B.zero i,asScalar]
    · rfl

theorem many_prices (v : Fin n) :
    (B.manySweep H clear).prices v = B.C.firstPrice (B.manyOrdinary H) 1 v := by
  funext a
  simp only [Sweep.prices,manySweep,CycleOdd.Trace.firstPrice,Fin.sum_univ_one,B.slot_iff]
  congr 1
  by_cases h : ∃ i, (v,a) = B.C.left i
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    simp [hi,B.C.left_inj.eq_iff]
  simp [show ∀ i, (v,a) ≠ B.C.left i from fun i e => h ⟨i,e⟩]

/-- K can be the starting table or the table reached after a motion.
In both cases the price direction is computed at H. -/
theorem many_rate {K : Table n m ℝ} {p q : Port n m} (edge : Link B.dom K B.current p q) :
    TriangleFree.rate ((B.manySweep H clear).prices p.1) (B.current p.1) p.2 =
      B.unionSlope H p := by
  simp only [TriangleFree.rate,Sweep.prices,manySweep,Fin.sum_univ_one,Prod.mk.eta]
  by_cases mark : B.slot p = some 0
  · obtain ⟨j,rfl⟩ := (B.slot_iff p).mp mark
    rw [B.union_left H j,(B.many_zero H j).1]
    simp [mark,directionSign,B.zero j]
  have off : B.outside p := by
    intro j
    refine ⟨fun h => mark ((B.slot_iff p).mpr ⟨j,h⟩),?_⟩
    intro h
    subst p
    exact B.many_retired K j q edge
  cases h : B.current p.1 p.2 <;> simp [mark,manyOrdinary,ite_eq_left off,directionSign,h]

theorem many_safe (miss : ¬ B.hit H) :
    (B.manySweep H clear).Safe B.dom H B.current := by
  intro v i j turn
  have e : Link B.dom H B.current (v,i) (v,j) := ⟨rfl,turn⟩
  have left := B.many_rate H clear e
  have right := B.many_rate H clear e.symm
  dsimp only at left right
  rw [left,right]
  exact B.union_safe H clear miss e

end
end TriangleFree.Search.FirstCycle
