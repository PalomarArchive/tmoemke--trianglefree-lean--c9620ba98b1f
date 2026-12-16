-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Transition

@[expose] public section

/-!
Right arguments of real visits are retired. At insertion prices a
turn on the projected real table stays in an old turn component.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
  {X Y : Position W D K} {T : X.L.Round k} {r p q : Port n m}
  (step : X.Step T Y r)
include step

theorem fiber_at_insertion (v : Fin n) :
    FiberMax (X.S v) (X.current v) (T.proj X.A v) (Y.current v) := by
  unfold current
  rw [step.stored]
  exact T.freeze_score X.A X.S X.G X.p Y.p step.prices.hidden v

theorem real_inside (edge : Link Y.S Y.current Y.A p q) :
    Relation.EqvGen X.turn (.inl p) (.inl q) := by
  obtain ⟨v,i⟩ := p
  obtain ⟨w,j⟩ := q
  obtain ⟨eq,ne,peak⟩ := edge
  change v = w at eq
  subst w
  have turns (l : Fin k) (p q : Port n m)
      (hl : T.C.left l = .inl p) (hr : T.C.right l = .inl q) :
      Link X.S X.current X.A p q := by
    have e := step.allowed.turns l
    rw [hl,hr] at e
    exact e
  have eqv := (T.fiber X.A X.S X.current v).unique (step.fiber_at_insertion v)
      (fun _ _ => rfl)
  change MaxWord (Y.S v) (Y.current v) (flip (Y.A v) i j) at peak
  rw [step.domain,step.assignment] at peak
  have old : Turn (T.dom X.A X.S v) (T.score X.A X.S X.current v)
      (T.project X.A X.A v) i j := by
    refine ⟨ne,peak.1,fun U hU => ?_⟩
    rw [eqv U hU,eqv _ peak.1]
    exact peak.2 U hU
  have path := T.no_merge X.A X.S X.current X.exchange X.now.peak turns v
    (Relation.EqvGen.rel _ _ old)
  clear ne peak old
  unfold TurnComponent at path
  induction path with
  | rel a b h => exact .rel _ _ (show Link X.S X.current X.A (v,a) (v,b) from ⟨rfl,h⟩)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem retired (i : Fin k) (hr : T.C.right i = .inl p) :
    ¬ Link Y.S Y.current Y.A p q := by
  intro edge
  have mem := edge.2.2.1
  rw [step.domain] at mem
  obtain ⟨U,_,eq⟩ := Finset.mem_image.mp mem
  obtain ⟨a,hl⟩ : ∃ a : Port n m, T.C.left i = .inl a := by
    cases t : T.visit i with
    | none =>
      obtain ⟨a,_,h,_⟩ := T.real i t
      exact ⟨a,h⟩
    | some g =>
      obtain ⟨_,_,_,_,_,_,h⟩ := T.center i g t
      simp [hr] at h
  have erased : T.proj X.A p.1 U p.2 = false :=
    (T.project_pair X.A step.allowed.gate (fun _ => U) i hl hr).2
  have curr : Y.A p.1 p.2 = false := by
    rw [step.assignment]
    exact (T.project_pair X.A step.allowed.gate X.A i hl hr).2
  rw [eq] at erased
  simp [flip,curr] at erased

theorem fresh_mark (hp : p ∈ T.fresh) : Y.L.marked p := by
  rw [step.layout]
  exact ⟨T.fresh,(T.mem_next step.pos).mpr (.inl rfl),hp⟩

theorem fresh_bad : Y.bits (.inl r) ≠ Y.bits (Y.L.mate (.inl r)) := by
  rw [Layout.mate,ite_eq_left (step.fresh_mark step.root)]
  exact (step.marks r (step.fresh_mark step.root)).mpr rfl

theorem old_ordinary (away : T.away p) (plain : ¬ X.L.marked p) :
    p ∉ T.fresh ∧ Y.L.mate (.inl p) = .inl (X.L.wire p) := by
  have old : p ∉ T.fresh := by
    intro hp
    obtain ⟨i,hi⟩ := T.mem_fresh.mp hp
    cases ev : T.visit i with
    | none =>
      obtain ⟨a,_,hl,_⟩ := T.real i ev
      rw [T.group_real hl,Finset.mem_singleton] at hi
      subst a
      exact (away i).1 hl.symm
    | some g =>
      rw [T.group_center ev] at hi
      exact plain ⟨g,(T.center i g ev).1,(Finset.mem_filter.mp hi).1⟩
  have new : ¬ Y.L.marked p := by
    rw [step.layout]
    rintro ⟨g,hg,hp⟩
    rcases (T.mem_next step.pos).mp hg with rfl | untouched
    · exact old hp
    exact plain ⟨g,(T.mem_untouched.mp untouched).1,hp⟩
  refine ⟨old,?_⟩
  rw [Layout.mate,ite_eq_right new,step.layout]
  exact congrArg Sum.inl (show (T.next step.pos).wire p = X.L.wire p from ite_eq_left away)

end TriangleFree.Search.Position.Step
