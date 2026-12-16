-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBonusPull
public import TriangleFree.CertHeight

@[expose] public section

/-!
A description at a cut of the final score on every original word.
Each later real visit contributes a nonnegative parity bonus. At
every live mark the linear coefficient and all the bonuses involving
that mark sum to the height of its row, including all ancestors.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual TriangleFree.Dual.Reorder
open scoped Classical
noncomputable section

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {Z : Position W D K} {T : X.L.Round k} {r : Port n m}
    {q : Port n m → ℝ} {J : Fin n → List (ParitySite m × ℝ)}

structure View (X : Cut W D K) (Z : Position W D K) (q : Port n m → ℝ)
    (J : Fin n → List (ParitySite m × ℝ)) : Prop where
  paid : ∀ v U, Z.paid v U = priced K X.H X.B.π X.B.fee v U +
    priceScore q v (X.B.f v U) + total (J v) (X.B.f v U)
  nonneg : ∀ v, ∀ b ∈ J v, 0 ≤ b.2
  marks : ∀ a, X.L.marked a → 0 ≤ q a
  height : ∀ g ∈ X.L.groups, ∀ a ∈ g,
    Z.rowHeight (g.image X.B.frame.lab) = q a + pathHeight (J a.1) a.2

theorem View.initial (Z : Position W D K) : Z.cut.View Z Z.p (fun _ => []) := by
  refine ⟨fun v U => ?_,by simp,Z.now.funds.nonneg,fun g hg a ha => ?_⟩
  · rw [total,add_zero]
    exact Z.payment.full v U
  rw [pathHeight,add_zero]
  exact Position.rowHeight_price (X := Z) hg ha

def beforeList (T : X.L.Round k) (q : Port n m → ℝ) (J : Fin n → List (ParitySite m × ℝ))
    (v : Fin n) := block (T.sites X.A v) (fun i => q (v,i)) ++ J v

namespace Step
variable (step : X.Step T Y r) (view : Y.View Z q J)
include step

omit step in
theorem before_out {v : Fin n} {i : Fin m} (away : T.away (v,i)) :
    pathHeight (beforeList (X := X) T q J v) i = pathHeight (J v) i := by
  apply pathHeight_outside
  intro s hs
  obtain ⟨j,l,w,_⟩ := T.mem_sites X.A hs
  exact ⟨fun e => (away j).1 (by rw [l,e]),fun e => (away j).2 (by rw [w,e])⟩

include view

theorem before_in {v : Fin n} {i : Fin m} (used : ¬T.away (v,i)) :
    pathHeight (beforeList (X := X) T q J v) i = Z.rowHeight (T.newRow X.B X.A X.c) := by
  obtain ⟨s,hs,hi⟩ := step.site_of_used used
  have lab : T.newRow X.B X.A X.c = T.fresh.image Y.B.frame.lab := by rw [step.labels]; rfl
  obtain ⟨j,l,_⟩ := T.mem_sites X.A hs
  rw [beforeList,pathHeight_block (T.sites_pairwise X.A v) _ _ hs hi,lab]
  exact (view.height _ step.fresh_group _ (T.fresh_of_left l)).symm

theorem before_view (tail : Y.GateStack (fun _ => Finset.univ) Z.cut) :
    X.View Z (X.before T Y q) (beforeList (X := X) T q J) := by
  refine ⟨fun v U => (view.paid v U).trans (step.before_table q v U _).symm,?_,?_,?_⟩
  · intro v b hb
    rcases List.mem_append.mp hb with new | old
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp new
      exact view.marks _ (step.site_mark hs)
    exact view.nonneg v b old
  · intro a ha
    refine add_nonneg (step.prices.old.nonneg _ ha) ?_
    by_cases h : T.away a
    · simpa only [ite_eq_left h] using view.marks _ (step.old_mark_outside ha h)
    simp [h]
  intro g hg a ha
  by_cases stay : g ∈ T.untouched
  · have away := T.untouched_away stay ha
    rw [before,Pi.add_apply,ite_eq_left away,step.frozen_off stay ha,zero_add,
      Step.before_out (X := X) (J := J) (q := q) away,Finset.image_congr (step.stable_label stay)]
    exact view.height _ (step.untouched_group stay) _ ha
  rw [step.height_absorbed tail hg stay ha,before,Pi.add_apply,Pi.sub_apply]
  by_cases away : T.away a
  · have mem : a ∈ T.fresh := by
      obtain ⟨i,hi⟩ := not_forall.mp (fun h => stay (T.mem_untouched.mpr ⟨hg,h⟩))
      refine T.mem_fresh.mpr ⟨i,?_⟩
      rw [T.group_center (not_not.mp hi)]
      exact Finset.mem_filter.mpr ⟨ha,away⟩
    have lab : T.newRow X.B X.A X.c = T.fresh.image Y.B.frame.lab := by rw [step.labels]; rfl
    rw [ite_eq_left away,step.prices.fresh _ mem,sub_zero,add_assoc,
      Step.before_out (X := X) (J := J) (q := q) away,lab,view.height _ step.fresh_group _ mem]
  rw [ite_eq_right away,step.prices.hidden _ away,sub_zero,add_zero,step.before_in view away]

end Step
end
end TriangleFree.Search.Cut
