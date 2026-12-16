-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveHitLift
public import TriangleFree.FreshBranch

@[expose] public section

/-!
A hit immediately after contraction can be undone at insertion prices.
The resulting assignment lives on the actual predecessor layout. It
repairs the cycle and the target, keeping both bits on every surviving
disagreement. No positivity or witness assumption is needed to lift.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
include step

theorem insertion_targets (p : Port n m) :
    (Y.net (.inl r) step.fresh_bad).Target (.inl p) ↔
      Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 := by
  have hm := step.fresh_mark step.root
  change (Y.bits (.inl p) ≠ Y.bits (Y.L.mate (.inl p)) ∧
    ¬ (Sum.inl p = Sum.inl r ∨ Sum.inl p = Y.L.mate (.inl r))) ↔ _
  rw [Layout.mate,Layout.mate,ite_eq_left hm]
  by_cases hp : Y.L.marked p
  · rw [ite_eq_left hp,Y.L.marked_fixed hp]
    change (Y.A p.1 p.2 ≠ Y.c p ∧ _) ↔ _
    simp [step.marks p hp]
  have ne : p ≠ r := fun eq => hp (eq.symm ▸ hm)
  simp [hp,ne,bits,directions]

theorem insertion_target_real {z} (target : (Y.net (.inl r) step.fresh_bad).Target z) :
    ∃ t, z = Sum.inl t ∧ ¬Y.L.marked t ∧ Y.A t.1 t.2 ≠ Y.A (Y.L.wire t).1 (Y.L.wire t).2 := by
  rcases z with p | p
  · have bad := (step.insertion_targets p).mp target
    exact ⟨p,rfl,fun hp => bad (by rw [Y.L.marked_fixed hp]),bad⟩
  have bad : Y.bits (.inr p) ≠ Y.bits (Y.L.mate (.inr p)) := target.1
  by_cases hp : Y.L.marked p
  · rw [Layout.mate,ite_eq_left hp] at bad
    have eq := (step.marks p hp).mp bad.symm
    apply (target.2 (.inr ?_)).elim
    change Sum.inr p = Y.L.mate (.inl r)
    rw [eq,Layout.mate,ite_eq_left (step.fresh_mark step.root)]
  rw [Layout.mate,ite_eq_right hp] at bad
  exact (bad rfl).elim

theorem undo_hit (hit : (Y.net (.inl r) step.fresh_bad).Hit) :
    ∃ A c, ∃ act : Active X.L X.S X.G X.p A c, ∃ t : Port n m,
      Y.A t.1 t.2 ≠ Y.A (Y.L.wire t).1 (Y.L.wire t).2 ∧
      (∀ p : Port n m, X.L.marked p → A p.1 p.2 = c p) ∧
      (∀ p : Port n m, A p.1 p.2 ≠ A (X.L.wire p).1 (X.L.wire p).2 ↔
        Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 ∧ p ≠ t ∧ p ≠ Y.L.wire t) ∧
      (∀ p : Port n m, A p.1 p.2 ≠ A (X.L.wire p).1 (X.L.wire p).2 →
        A p.1 p.2 = Y.A p.1 p.2) ∧ (X.refresh act).value = Y.value ∧
      (X.Witnessed → (X.refresh act).Witnessed) := by
  obtain ⟨U,d,post,z,target,repair,_,_,keep,s,hs,sel,branch⟩ := step.branch_hit hit
  obtain ⟨t,rfl,plain,bad⟩ := step.insertion_target_real target
  have agrees (p : Port n m) (hp : Y.L.marked p) : U p.1 p.2 = d p := by
    by_contra diff
    have fault : (Y.refresh post).bits (.inl p) ≠ (Y.refresh post).bits (Y.L.mate (.inl p)) := by
      rw [Layout.mate,ite_eq_left hp]
      exact diff
    obtain ⟨no,notRoot,_⟩ := (repair _).mp fault
    exact (step.insertion_targets p).mp ⟨no,notRoot⟩ (by rw [Y.L.marked_fixed hp])
  obtain ⟨A,c,act,_,marks,old⟩ := step.hit_lift post agrees hs sel branch
  have target_eq (p : Port n m) : U p.1 p.2 ≠ U (Y.L.wire p).1 (Y.L.wire p).2 ↔
      Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 ∧ p ≠ t ∧ p ≠ Y.L.wire t := by
    by_cases hp : Y.L.marked p
    · simp [Y.L.marked_fixed hp]
    have eq := repair (.inl p)
    rw [Layout.mate,ite_eq_right hp,Layout.mate,ite_eq_right plain] at eq
    rw [← step.insertion_targets p,Network.Target,and_assoc]
    simp only [ne_eq,Sum.inl.injEq] at eq
    exact eq
  refine ⟨A,c,act,t,bad,marks,fun p => (old p).1.trans (target_eq p),fun p fault => ?_,
    (X.stable_switch act).1.trans step.cap.symm,(X.stable_switch act).2⟩
  obtain ⟨h,ne,_⟩ := (target_eq p).mp ((old p).1.mp fault)
  have oldTarget := (step.insertion_targets p).mpr h
  exact ((old p).2 fault).trans (keep (.inl p) oldTarget.1 oldTarget.2
    (fun e => ne (Sum.inl.inj e)))

end TriangleFree.Search.Position.Step
