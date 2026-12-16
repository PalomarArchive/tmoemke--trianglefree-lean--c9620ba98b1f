-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchRelease

@[expose] public section

/-!
Lift an alternate maximizing assignment across a layer that did not
touch its exceptional center. The unique selected output at the new
center determines a consistent orientation of the hidden trace.
No live price or optimality hypothesis at the intermediate layer
is required. The set and signs of ordinary faults are preserved.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {T : X.L.Round k} {r : Port n m}
    {g : Finset (Port n m)} {U : Assignment n m}

theorem lift_alt (step : X.Step T Y r)
    (top : ∀ v, MaxWord (D v) (Z.paid v) (U v))
    (rev : ∀ v C, MaxWord (D v) (Z.paid v) C → Y.B.f v C = Y.B.project U v →
      ∀ s ∈ T.sites X.A v, Y.B.project U v s.i = false →
        ∃ C', MaxWord (D v) (Z.paid v) C' ∧ X.B.f v C' = flip (X.B.f v C) s.i s.j)
    (stay : g ∈ T.untouched)
    (off : ∀ p ∈ g, Y.B.project U p.1 p.2 = false)
    (single : ∀ j ∈ Y.L.groups, j ≠ g → ∃! p, p ∈ j ∧ Y.B.project U p.1 p.2 = true) :
    ∃ B, (∀ v, MaxWord (D v) (Z.paid v) (B v)) ∧ Y.B.project B = Y.B.project U ∧
      (∀ p ∈ g, X.B.project B p.1 p.2 = false) ∧
      (∀ j ∈ X.L.groups, j ≠ g → ∃! p, p ∈ j ∧ X.B.project B p.1 p.2 = true) ∧
      (∀ p : Port n m, X.B.project B p.1 p.2 ≠ X.B.project B (X.L.wire p).1 (X.L.wire p).2 ↔
        Y.B.project U p.1 p.2 ≠ Y.B.project U (Y.L.wire p).1 (Y.L.wire p).2) ∧
      (∀ p : Port n m, Y.B.project U p.1 p.2 ≠ Y.B.project U (Y.L.wire p).1 (Y.L.wire p).2 →
        X.B.project B p.1 p.2 = Y.B.project U p.1 p.2) := by
  have one := single _ step.fresh_group (fun e =>
    Finset.disjoint_left.mp (T.fresh_apart stay) step.root (e ▸ step.root))
  obtain ⟨p,hp,on⟩ := one.exists
  obtain ⟨j,part⟩ := T.mem_fresh.mp hp
  obtain ⟨b,orient⟩ := step.orient_hit (Y.B.project U) (X.B.project U) j
  have maps := step.unwrap_single orient part on one (step.projection U)
  have fixed (v) (s) (hs : s ∈ T.sites X.A v) (yes : Y.B.project U v s.i = true) :
      X.B.project U v s.i = realBits b v s.i := by
    obtain ⟨i,l,_,_⟩ := T.mem_sites X.A hs
    have eq := one.unique ⟨T.fresh_of_left l,yes⟩ ⟨hp,on⟩
    have mem : p ∈ T.groupPart i := by rw [T.group_real l,Finset.mem_singleton]; exact eq.symm
    have same : i = j := by
      by_contra ne
      exact Finset.disjoint_left.mp (T.group_apart i j ne) mem part
    subst i
    have first := orient.start
    rw [l] at first
    exact first.symm
  choose B peak projects using step.orient_fixed_fiber top rev maps fixed
  have old : X.B.project B = realBits b := funext projects
  refine ⟨B,peak,by rw [← step.projection,old,maps],?_⟩
  rw [old]
  refine ⟨fun a ha => (orient.outside _ (T.untouched_away stay ha)).trans (off a ha),
    ?_,fun a => (step.unwrap_faults orient a).1,
    fun a h => (step.unwrap_faults orient a).2 ((step.unwrap_faults orient a).1.mpr h)⟩
  intro h hh ne
  by_cases live : h ∈ T.untouched
  · have eq (a) (ha : a ∈ h) : realBits b a.1 a.2 = Y.B.project U a.1 a.2 :=
      orient.outside _ (T.untouched_away live ha)
    obtain ⟨a,⟨ha,yes⟩,uniq⟩ := single h (step.untouched_group live) ne
    exact ⟨a,⟨ha,(eq a ha).trans yes⟩,fun d hd =>
      uniq d ⟨hd.1,(eq d hd.1).symm.trans hd.2⟩⟩
  have eq (a) (ha : a ∈ h) : realBits b a.1 a.2 = b (.inr a) :=
    agrees_old_marks orient _ ⟨_,hh,ha⟩
  obtain ⟨a,⟨ha,yes⟩,uniq⟩ := step.center_absorbed orient part one on h hh live
  exact ⟨a,⟨ha,(eq a ha).trans yes⟩,fun d hd =>
    uniq d ⟨hd.1,(eq d hd.1).symm.trans hd.2⟩⟩

end TriangleFree.Search.Position.Step
