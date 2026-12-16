-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FreshWalk
public import TriangleFree.LiveHit

@[expose] public section

/-!
A hit at insertion selects a single fresh mark. At any other visit
of that contraction all exterior real arguments in the old turn
component keep their old values.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
  {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
  {V : Finset (Port n m ⊕ Port n m)}
  {a b t : Port n m ⊕ Port n m} {l : ℕ} (step : X.Step T Y r)
include step

theorem first_spoke (edge : Y.turn (.inr r) b) :
    ∃ s ∈ T.fresh, b = .inr s ∧ Y.L.mate b = .inl s ∧ Y.bits b = Y.bits (Y.L.mate b) := by
  cases b with
  | inl _ => exact False.elim edge
  | inr s =>
    obtain ⟨g,hg,hr,hs,ne⟩ := edge
    rw [step.layout] at hg
    have eq := ((T.mem_next step.pos).mp hg).resolve_right (fun old =>
      Finset.disjoint_left.mp (T.fresh_apart old) step.root hr)
    subst g
    have mate : Y.L.mate (.inr s) = .inl s := by
      rw [Layout.mate,ite_eq_left (step.fresh_mark hs)]
    refine ⟨s,hs,rfl,mate,?_⟩
    rw [mate]
    exact (not_ne_iff.mp fun bad => ne (by rw [(step.marks s (step.fresh_mark hs)).mp bad])).symm

theorem first_arm (root : (Y.net (.inl r) step.fresh_bad).Root a)
    (walk : (Y.net (.inl r) step.fresh_bad).Walk a t l V) :
    ∃ s, ∃ i, s ∈ T.groupPart i ∧ Sum.inl s ∈ V ∧
      ∀ p : Port n m, Sum.inl p ∈ V → T.C.Arm X.turn i (.inl p) := by
  change a = .inl r ∨ a = Y.L.mate (.inl r) at root
  rw [Layout.mate,ite_eq_left (step.fresh_mark step.root)] at root
  rcases root with rfl | rfl
  · obtain ⟨i,hi⟩ := T.mem_fresh.mp step.root
    exact ⟨r,i,hi,walk.ends.1,fun p => step.arm_walk walk (.start (.inl rfl))
      (fun _ _ => by simp) (arm_start hi) (.inl p)⟩
  have ir : (Y.net (.inl r) step.fresh_bad).Input (.inr r) := by
    refine .start (.inr ?_)
    change Sum.inr r = Y.L.mate (.inl r)
    rw [Layout.mate,ite_eq_left (step.fresh_mark step.root)]
  cases walk with
  | last edge target =>
    obtain ⟨_,_,_,_,ok⟩ := step.first_spoke edge
    exact (target.1 ok).elim
  | @more _ q _ _ U edge ok tail =>
    obtain ⟨s,hs,hq,mate,_⟩ := step.first_spoke edge
    obtain ⟨i,hi⟩ := T.mem_fresh.mp hs
    have input := Network.Input.step ir edge ok
    have eq : (Y.net (.inl r) step.fresh_bad).mate q = .inl s := mate
    rw [eq] at input tail
    refine ⟨s,i,hi,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem tail.ends.1),?_⟩
    intro p hp
    have mem : Sum.inl p ∈ U := by simpa [hq] using hp
    exact step.arm_walk tail input (fun _ _ => by simp) (arm_start hi) _ mem

theorem branch_hit (hit : (Y.net (.inl r) step.fresh_bad).Hit) :
    ∃ U c, ∃ act : Active Y.L Y.S Y.G Y.p U c, ∃ t,
      (Y.net (.inl r) step.fresh_bad).Target t ∧
      (∀ z, (Y.refresh act).bits z ≠ (Y.refresh act).bits (Y.L.mate z) ↔
        ¬ (Y.net (.inl r) step.fresh_bad).ok z ∧ ¬ (Y.net (.inl r) step.fresh_bad).Root z ∧
          z ≠ t ∧ z ≠ Y.L.mate t) ∧
      (Y.refresh act).value = Y.value ∧ (Y.Witnessed → (Y.refresh act).Witnessed) ∧
      (∀ z, ¬ (Y.net (.inl r) step.fresh_bad).ok z →
        ¬ (Y.net (.inl r) step.fresh_bad).Root z → z ≠ t → (Y.refresh act).bits z = Y.bits z) ∧
      ∃ s ∈ T.fresh, U s.1 s.2 = true ∧
        ∀ i, s ∉ T.groupPart i → ∀ p : Port n m,
          Relation.EqvGen X.turn (T.C.left i) (.inl p) → T.away p → U p.1 p.2 = Y.A p.1 p.2 := by
  obtain ⟨a,t,l,V,root,w,short⟩ := hit.shortest
  have ord := w.ordered (step.no_collision step.fresh_bad) (.start root) short
  obtain ⟨U,c,act,flip⟩ := Y.switch_ordered ord rfl
  have repair := w.repair_bits root (fun _ => Iff.rfl) flip
  obtain ⟨s,i,hi,mem,all⟩ := step.first_arm root w
  have hs := T.mem_fresh.mpr ⟨i,hi⟩
  refine ⟨U,c,act,t,w.ends.2.2.1,repair.1,(Y.stable_switch act).1,
    (Y.stable_switch act).2,repair.2,s,hs,?_,?_⟩
  · have bit := flip (.inl s)
    rw [ite_eq_left mem] at bit
    change U s.1 s.2 = !(Y.A s.1 s.2) at bit
    rw [bit,step.zero s hs]
    rfl
  intro j hj p path _
  have outside : Sum.inl p ∉ V := by
    intro here
    have eq := T.C.arm_unique X.L.mate_inv step.allowed.turns step.separate X.generic
      (all p here) path
    exact hj (eq ▸ hi)
  have bit := flip (.inl p)
  rw [ite_eq_right outside] at bit
  exact bit

end TriangleFree.Search.Position.Step
