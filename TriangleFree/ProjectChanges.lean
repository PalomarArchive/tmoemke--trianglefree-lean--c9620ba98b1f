-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Project
public import TriangleFree.Changes

@[expose] public section

/-!
Lift each generating word through an attaining fiber. Integral
combinations retain the exact score change and the exterior changes.
At a real site the new mark records the parity of the old changes.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual

variable {n m k : ℕ} {L : Layout (Port n m)} (T : L.Round k)
    (A : Assignment n m) (S : Domain n m) (G : Table n m ℝ)
    (gate : ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q → p.1 = q.1)

theorem lift_word {U : Assignment n m} (hu : accepts (T.dom A S) U) :
    ∃ X, accepts S X ∧ T.project A X = U ∧ eval X G = eval U (T.score A S G) := by
  choose X hx proj eq using fun v => (T.fiber A S G v).attained (U v) (hu v)
  exact ⟨X,hx,funext proj,Finset.sum_congr rfl fun v _ => eq v⟩

private theorem mark_parity (a x y z w : Bool) :
    Even (((if x then (1 : ℤ) else 0) - (if z then 1 else 0)) -
      ((if y then 1 else 0) - (if w then 1 else 0)) -
      ((if xor a (xor x y) then 1 else 0) - (if xor a (xor z w) then 1 else 0))) := by
  revert a x y z w
  decide

include gate

theorem lift_pair (X Y : Assignment n m) :
    T.Lifted (change X Y) (change (T.project A X) (T.project A Y)) := by
  constructor
  · intro p off
    rw [change,change,T.project_outside A X p off,T.project_outside A Y p off]
  intro j p q hl hr
  obtain ⟨xl,xr⟩ := T.project_pair A gate X j hl hr
  obtain ⟨yl,yr⟩ := T.project_pair A gate Y j hl hr
  simp only [change,xl,xr,yl,yr,sub_self,and_true]
  exact mark_parity _ _ _ _ _

theorem lift_changes {y : Port n m → ℤ} {v : ℝ}
    (h : Changes (T.dom A S) (T.score A S G) y v) :
    ∃ x, Changes S G x v ∧ T.Lifted x y := by
  induction h with
  | zero => exact ⟨0,.zero,by simp [Lifted]⟩
  | pair U V hu hv =>
    obtain ⟨X,hx,rfl,hX⟩ := T.lift_word A S G hu
    obtain ⟨Y,hy,rfl,hY⟩ := T.lift_word A S G hv
    rw [← hX,← hY]
    exact ⟨_,.pair X Y hx hy,T.lift_pair A gate X Y⟩
  | add _ _ u v =>
    obtain ⟨x,hx,off,marks⟩ := u
    obtain ⟨x',hx',off',marks'⟩ := v
    refine ⟨_,.add hx hx',fun p hp => ?_,fun j p q hl hr => ?_⟩
    · simp [off p hp,off' p hp]
    obtain ⟨⟨a,ha⟩,zero⟩ := marks j p q hl hr
    obtain ⟨⟨b,hb⟩,zero'⟩ := marks' j p q hl hr
    exact ⟨⟨a+b,by simp only [Pi.add_apply]; omega⟩,by simp [zero,zero']⟩
  | scale c _ u =>
    obtain ⟨x,hx,off,marks⟩ := u
    refine ⟨_,.scale c hx,fun p hp => ?_,fun j p q hl hr => ?_⟩
    · simp [off p hp]
    obtain ⟨⟨a,ha⟩,zero⟩ := marks j p q hl hr
    exact ⟨⟨c*a,by simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,ha,mul_add]⟩,by simp [zero]⟩

end TriangleFree.Search.Layout.Round
