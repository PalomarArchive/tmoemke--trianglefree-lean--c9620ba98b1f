-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FreshArm

@[expose] public section

/-!
After leaving the fresh center, a walk to a target stays in the old
branch of its first real mark. The first mark can be inherited.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
  {X Y : Position W D K} {T : X.L.Round k} {r s : Port n m}
  {U : Finset (Port n m ⊕ Port n m)}
  {a b t : Port n m ⊕ Port n m} {l : ℕ} {i : Fin k}

theorem arm_start (hs : s ∈ T.groupPart i) : T.C.Arm X.turn i (.inl s) := by
  cases t : T.visit i with
  | none =>
    obtain ⟨p,_,hl,_⟩ := T.real i t
    rw [T.group_real hl,Finset.mem_singleton] at hs
    rw [hs,← hl]
    exact .start
  | some g =>
    obtain ⟨hg,p,hp,_,_,hl,_⟩ := T.center i g t
    rw [T.group_center t] at hs
    obtain ⟨gs,away⟩ := Finset.mem_filter.mp hs
    have mark : X.L.marked s := ⟨g,hg,gs⟩
    have path : Relation.EqvGen X.turn (T.C.left i) (.inr s) := by
      rw [hl]
      exact center_path hg hp gs
    have arm : T.C.Arm X.turn i (.inr s) := .inside .start path
    have next := arm.wire ((T.away_clone mark).mp away)
    rwa [Layout.mate,ite_eq_left mark] at next

def Outside (T : X.L.Round k) (a : Port n m ⊕ Port n m) :=
  ∀ p ∈ T.fresh, a ≠ Sum.inr p

variable (step : X.Step T Y r)
include step

theorem arm_inside (ext : Outside T a) (edge : Y.turn a b) :
    Relation.EqvGen X.turn a b := by
  cases a <;> cases b
  · exact step.real_inside edge
  · exact False.elim edge
  · exact False.elim edge
  · rename_i p q
    obtain ⟨g,hg,hp,hq,_⟩ := edge
    rw [step.layout] at hg
    have old := ((T.mem_next step.pos).mp hg).resolve_left (fun e => ext p (e ▸ hp) rfl)
    exact center_path (T.mem_untouched.mp old).1 hp hq

theorem arm_cross (ext : Outside T a) (edge : Y.turn a b)
    (input : (Y.net (.inl r) step.fresh_bad).Input a)
    (ok : (Y.net (.inl r) step.fresh_bad).ok b) :
    T.off b ∧ Y.L.mate b = X.L.mate b ∧ Outside T (Y.L.mate b) := by
  cases a <;> cases b
  · rename_i p q
    have no : q ∉ T.fresh := by
      intro hq
      have mr : Y.L.mate (.inl r) = .inr r := by
        rw [Layout.mate,ite_eq_left (step.fresh_mark step.root)]
      have mq : Y.L.mate (.inl q) = .inr q := by
        rw [Layout.mate,ite_eq_left (step.fresh_mark hq)]
      have iq : (Y.net (.inl r) step.fresh_bad).Input (.inr q) := by
        rw [← mq]
        exact Network.Input.step (N := Y.net (.inl r) step.fresh_bad) (p := .inl p) (q := .inl q) input edge ok
      have ir : (Y.net (.inl r) step.fresh_bad).Input (.inr r) := .start (.inr mr.symm)
      have neq : Y.c r ≠ Y.c q := by
        change Y.bits (.inl q) = Y.bits (Y.L.mate (.inl q)) at ok
        rw [mq] at ok
        have bad := (step.marks r (step.fresh_mark step.root)).mpr rfl
        intro e
        apply bad
        rw [step.zero r step.root,e]
        exact (step.zero q hq).symm.trans ok
      have hg : T.fresh ∈ Y.L.groups := by
        rw [step.layout]
        exact (T.mem_next step.pos).mpr (.inl rfl)
      exact step.no_collision step.fresh_bad ⟨_,_,ir,iq,T.fresh,hg,step.root,hq,neq⟩
    have away : T.away q := by
      intro j
      refine ⟨fun e => no (T.fresh_of_left e.symm),fun e => ?_⟩
      exact step.retired j e.symm (Link.symm edge)
    by_cases mark : X.L.marked q
    · have kept : Y.L.marked q := by
        obtain ⟨g,hg,hq⟩ := mark
        rw [step.layout]
        refine ⟨g,(T.mem_next step.pos).mpr (.inr (T.mem_untouched.mpr ⟨hg,?_⟩)),hq⟩
        intro j hj
        apply no
        apply T.mem_fresh.mpr
        exact ⟨j,by rw [T.group_center hj]; exact Finset.mem_filter.mpr ⟨hq,away⟩⟩
      rw [Layout.mate,ite_eq_left kept,Layout.mate,ite_eq_left mark]
      exact ⟨away,rfl,fun _ hp e => no ((Sum.inr.inj e).symm ▸ hp)⟩
    rw [(step.old_ordinary away mark).2,Layout.mate,ite_eq_right mark]
    exact ⟨away,rfl,fun _ _ => by simp⟩
  · exact False.elim edge
  · exact False.elim edge
  · rename_i p q
    obtain ⟨g,hg,hp,hq,_⟩ := edge
    have new : Y.L.marked q := ⟨g,hg,hq⟩
    rw [step.layout] at hg
    have old := ((T.mem_next step.pos).mp hg).resolve_left (fun e => ext p (e ▸ hp) rfl)
    have mark : X.L.marked q := ⟨g,(T.mem_untouched.mp old).1,hq⟩
    rw [Layout.mate,ite_eq_left new,Layout.mate,ite_eq_left mark]
    exact ⟨(T.away_clone mark).mp (T.untouched_away old hq),rfl,fun _ _ => by simp⟩

theorem arm_walk (walk : (Y.net (.inl r) step.fresh_bad).Walk a t l U)
    (input : (Y.net (.inl r) step.fresh_bad).Input a) (ext : Outside T a)
    (arm : T.C.Arm X.turn i a) :
    ∀ z ∈ U, T.C.Arm X.turn i z := by
  induction walk with
  | last edge target =>
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact arm
    rw [Finset.mem_singleton.mp hz]
    exact .inside arm (step.arm_inside ext edge)
  | more edge ok tail ih =>
    have out := arm.inside (step.arm_inside ext edge)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact arm
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact out
    obtain ⟨off,eq,ext'⟩ := step.arm_cross ext edge input ok
    exact ih (.step input edge ok) ext' (by rw [net]; dsimp only; rw [eq]; exact out.wire off) z hz

end TriangleFree.Search.Position.Step
