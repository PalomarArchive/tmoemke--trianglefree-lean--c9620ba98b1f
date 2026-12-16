-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ManySweep
public import TriangleFree.FirstShadow

@[expose] public section

/-!
While the charge of the first center increases, take all its marks
as roots. Every reached turn persists. At the first event we obtain
a crossing, hit or strictly larger union of reached inputs.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {G : Table n m ℝ}
    {D : Finset (Port n m)} (B : FirstCycle W S G D) (H : Table n m ℝ)
    {Z : Assignment n m}

theorem many_persist (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (clear : ¬ B.crossing H) (miss : ¬ B.hit H)
    {t : ℝ} (ht : (B.manySweep H clear).Tight B.dom H B.current t)
    (p q : Port n m) (hp : B.reached H p) (e : Link B.dom H B.current p q) :
    Link B.dom (fun v => motion (H v) ((B.manySweep H clear).prices v) t) B.current p q := by
  obtain ⟨v,i⟩ := p
  obtain ⟨w,j⟩ := q
  have eq : v = w := e.1
  subst w
  have left := B.many_rate H clear e
  have right := B.many_rate H clear e.symm
  dsimp only at left right
  have neutral : TriangleFree.rate ((B.manySweep H clear).prices v) (B.current v) i +
      TriangleFree.rate ((B.manySweep H clear).prices v) (B.current v) j = 0 := by
    rw [left,right]
    exact B.union_turn H clear miss hp e
  exact ⟨rfl,neutral_turn (top v) e.2 neutral (ht v)⟩

theorem many_motion (clear : ¬ B.crossing H) (t : ℝ) (v : Fin n) :
    adjust (H v) (B.C.firstPrice (fun p => t * B.manyOrdinary H p) t v) =
      motion (H v) ((B.manySweep H clear).prices v) t := by
  have price (i : Fin m) :
      B.C.firstPrice (fun p => t * B.manyOrdinary H p) t v i =
        t * (B.manySweep H clear).prices v i := by
    rw [B.many_prices H clear v]
    simp only [CycleOdd.Trace.firstPrice,mul_add,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  funext X
  simp only [adjust,pay,motion,price,Finset.mul_sum,mul_assoc]

/-- At every step the current words and all reached inputs survive.
The accumulated fees and ordinary prices from earlier steps can be
included in H. A feasible original assignment bounds the new step. -/
theorem many_advance (feas : Feasible W S Z)
    (ex : ∀ v, Exchange (B.dom v) (H v))
    (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (clear : ¬ B.crossing H) (miss : ¬ B.hit H) :
    ∃ (σ : Port n m → ℝ) (t : ℝ), 0 < t ∧
      (∀ p, σ (W.rev p) = -σ p) ∧
      (∀ i, σ (B.C.left i) = 0 ∧ σ (B.C.right i) = 0) ∧
      let H' := fun v => adjust (H v) (B.C.firstPrice σ t v)
      (∀ v, MaxWord (B.dom v) (H' v) (B.current v)) ∧
      (∀ p, B.reached H p → B.reached H' p) ∧
      (B.crossing H' ∨ B.hit H' ∨ ∃ p, B.reached H' p ∧ ¬ B.reached H p) := by
  let M := B.manySweep H clear
  have shadow := B.shadow M rfl B.slot_left (B.many_zero H) feas
  obtain ⟨t,seg⟩ := M.first_event (B.many_starts H clear) (B.many_root H clear)
    shadow ex top (B.many_safe H clear miss)
  have ht := seg.keep t seg.positive.le le_rfl
  refine ⟨fun p => t * B.manyOrdinary H p,t,seg.positive,?_,?_,?_⟩
  · intro p
    simp only [B.many_skew H clear p,mul_neg]
  · intro i
    simp [(B.many_zero H i).1,(B.many_zero H i).2]
  simp only [B.many_motion H clear]
  let K := fun v => motion (H v) (M.prices v) t
  have keep := B.union_keep H K (B.many_persist H top clear miss ht)
  refine ⟨ht,keep,?_⟩
  apply or_iff_not_imp_left.mpr
  intro nc
  apply or_iff_not_imp_left.mpr
  intro nh
  have noFee : ¬ M.Vanishes t := by simp [M,Sweep.Vanishes,manySweep]
  obtain ⟨v,i,j,hij,_,gain⟩ := seg.event.resolve_left noFee
  have e : Link B.dom K B.current (v,i) (v,j) := ⟨rfl,hij⟩
  have left := B.many_rate H clear e
  have right := B.many_rate H clear e.symm
  dsimp only at left right
  unfold M at gain
  rw [left,right] at gain
  exact B.union_gain H K keep nc nh e gain

end TriangleFree.Search.FirstCycle
