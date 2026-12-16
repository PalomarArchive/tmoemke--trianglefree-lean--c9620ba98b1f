-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveProbe
public import TriangleFree.FreshReturn

@[expose] public section

/-!
Projecting the alternate assignment for an untouched center gives at
most one selected mark at the new center. All newly installed marks,
including inherited ones, have test weight one. An old center whose
singleton is moved has nonnegative contribution. The one old center
whose singleton is removed can pay for only one new mark.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} {V : Assignment n m}
    {g : Finset (Port n m)} (step : X.Step T Y r)
include step
local notation "N" => Y.net (Sum.inl r) step.fresh_bad

theorem old_group (stay : g ∈ T.untouched) : g ∈ Y.L.groups := by
  rw [step.layout]
  exact (T.mem_next step.pos).mpr (.inr stay)

theorem other_agreement (stay : g ∈ T.untouched) (a) (ha : a ∈ g) :
    Y.A a.1 a.2 = Y.c a := by
  by_contra b
  have e := (step.marks a ⟨g,step.old_group stay,ha⟩).mp b
  exact Finset.disjoint_left.mp (T.fresh_apart stay) step.root (e ▸ ha)

theorem fresh_input (p : Port n m) (hp : p ∈ T.fresh) : (N).Input (.inl p) := by
  by_cases e : p = r
  · subst p
    exact .start (.inl rfl)
  have pick : Y.c r = true := by
    have ne := (step.marks r (step.fresh_mark step.root)).mpr rfl
    simpa [step.zero r step.root] using ne
  have eq : Y.A p.1 p.2 = Y.c p := not_ne_iff.mp
    (mt (step.marks p (step.fresh_mark hp)).mp e)
  have input : (N).Input (.inr r) := .start (.inr (show Y.L.mate (.inl r) = .inr r from
    ite_eq_left (step.fresh_mark step.root)).symm)
  have edge : (N).edge (.inr r) (.inr p) :=
    ⟨T.fresh,step.alternate.live,step.root,hp,show Y.c r ≠ Y.c p by
      rw [pick,← eq,step.zero _ hp]
      decide⟩
  have mate : (N).mate (.inr p) = .inl p := ite_eq_left (step.fresh_mark hp)
  have ok : (N).ok (.inr p) := by
    change Y.bits (.inr p) = Y.bits ((N).mate (.inr p))
    rw [mate]
    exact eq.symm
  exact mate ▸ Network.Input.step input edge ok

theorem test_deficit (stay : g ∈ T.untouched) (off : ∀ a ∈ g, V a.1 a.2 = false) :
    -1 ≤ ∑ a ∈ g, Y.testChange (N) V a := by
  obtain ⟨p,⟨hp,on⟩,uniq⟩ := Y.now.single g (step.old_group stay)
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp [testChange,step.other_agreement stay p hp,off p hp,on]
    exact Network.test_lower _ _
  intro q hq ne
  have no : Y.c q ≠ true := fun h => ne (uniq q ⟨hq,h⟩)
  simp [testChange,step.other_agreement stay q hq,off q hq,no]

theorem fresh_unique (stay : g ∈ T.untouched)
    (peak : ∀ v, MaxWord (Y.S v) (Y.current v) (V v)) (fixed : Y.SameOrdinary V)
    (off : ∀ a ∈ g, V a.1 a.2 = false)
    (single : ∀ j ∈ T.untouched, j ≠ g → ∃! p, p ∈ j ∧ V p.1 p.2 = true)
    (p q : Port n m) (hp : p ∈ T.fresh) (hq : q ∈ T.fresh)
    (on : V p.1 p.2 = true) (yes : V q.1 q.2 = true) : p = q := by
  have clear := step.no_collision step.fresh_bad
  have total := Y.test_bound clear peak fixed
  let f := Y.testChange (N) V
  change (∑ j ∈ Y.L.groups, ∑ a ∈ j, f a) ≤ 0 at total
  have old : -1 ≤ ∑ j ∈ T.untouched, ∑ a ∈ j, f a := by
    rw [← Finset.add_sum_erase _ _ stay]
    refine le_add_of_le_of_nonneg (step.test_deficit stay off) (Finset.sum_nonneg ?_)
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact Y.test_single clear (step.old_group mem) (step.other_agreement mem) (single j mem ne)
  have new : T.fresh ∉ T.untouched := by
    intro mem
    exact Finset.disjoint_left.mp (T.fresh_apart mem) step.root step.root
  have groups : Y.L.groups = insert T.fresh T.untouched := by
    rw [step.layout]
    ext j
    rw [T.mem_next step.pos,Finset.mem_insert]
  rw [groups,Finset.sum_insert new] at total
  have cost (a) (ha : a ∈ T.fresh) :
      f a = if V a.1 a.2 = true then 1 else 0 := by
    cases e : V a.1 a.2 <;>
      simp [f,testChange,step.zero a ha,e,Network.test_input (step.fresh_input a ha)]
  by_contra ne
  have two : (2 : ℝ) ≤ ∑ a ∈ T.fresh, f a := by
    have bound : ∑ a ∈ ({p,q} : Finset (Port n m)), f a ≤ ∑ a ∈ T.fresh, f a := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
      intro a ha _
      rw [cost _ ha]
      split <;> norm_num
    rw [Finset.sum_pair ne,cost p hp,cost q hq,on,yes] at bound
    norm_num at bound
    exact bound
  linarith

end TriangleFree.Search.Position.Step
