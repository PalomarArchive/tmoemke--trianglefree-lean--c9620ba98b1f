-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveUndoOrient

@[expose] public section

/-!
Choose all orientations for one active center. We require agreement
only at this center. The real bits and singleton choices at every
other active center remain fixed, even in the presence of a fault.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
    {q : Port n m → ℝ} {A U : Assignment n m} {c : Port n m → Bool}

structure Reopened (T : X.L.Round k) (Y : Position W D K)
    (U : Assignment n m) (c : Port n m → Bool)
    (B : Assignment n m) (f : Port n m → Bool) : Prop where
  projected : T.project X.A B = U
  exterior : ∀ p : Port n m, T.away p → B p.1 p.2 = U p.1 p.2
  ordinary : ∀ p : Port n m, B p.1 p.2 ≠ B (X.L.wire p).1 (X.L.wire p).2 ↔
    U p.1 p.2 ≠ U (Y.L.wire p).1 (Y.L.wire p).2
  single : ∀ g ∈ X.L.groups, ∃! a, a ∈ g ∧ f a = true
  kept : ∀ g ∈ T.untouched, ∀ a ∈ g, f a = c a
  restored : ∀ g ∈ X.L.groups, g ∉ T.untouched → ∀ a ∈ g, B a.1 a.2 = f a

namespace Step
variable (step : X.Step T Y r)
include step

theorem layer_reopen (act : Active Y.L Y.S Y.G q A c)
    (refs : X.References T Y q) (pos : 0 < q r)
    (top : ∀ v, MaxWord (Y.S v) (shift Y.G q v) (U v))
    (single : ∃! p, p ∈ T.fresh ∧ U p.1 p.2 = true) :
    ∃ B f, Reopened (X := X) T Y U c B f ∧
      ∀ v, MaxWord (X.S v) (X.layer T Y q v) (B v) := by
  obtain ⟨p,hp,on⟩ := single.exists
  obtain ⟨j,part⟩ := T.mem_fresh.mp hp
  choose V peak projects _ using fun v => step.layer_lift (top v)
  have proj : T.project X.A V = U := funext projects
  obtain ⟨b,orient⟩ := step.orient_hit U V j
  have maps := step.unwrap_single orient part on single proj
  let f (a : Port n m) := if ∃ g ∈ T.untouched, a ∈ g then c a else b (.inr a)
  have kept (g) (hg : g ∈ T.untouched) (a) (ha : a ∈ g) : f a = c a :=
    ite_eq_left ⟨g,hg,ha⟩
  have changed (g) (hg : g ∈ X.L.groups) (gone : g ∉ T.untouched)
      (a) (ha : a ∈ g) : f a = b (.inr a) := by
    refine ite_eq_right ?_
    rintro ⟨h,hh,mem⟩
    exact Finset.disjoint_left.mp (X.L.apart _ hg _ (T.mem_untouched.mp hh).1
      (fun e => gone (e.symm ▸ hh))) ha mem
  have singleton (g) (hg : g ∈ X.L.groups) : ∃! a, a ∈ g ∧ f a = true := by
    obtain ⟨l,hl,e⟩ : ∃ l : Port n m → Bool, (∃! a, a ∈ g ∧ l a = true) ∧ ∀ a ∈ g, f a = l a := by
      by_cases live : g ∈ T.untouched
      · exact ⟨c,act.single _ (step.untouched_group live),kept g live⟩
      exact ⟨_,step.center_absorbed orient part single on g hg live,changed g hg live⟩
    obtain ⟨a,⟨ha,yes⟩,unique⟩ := hl
    exact ⟨a,⟨ha,(e _ ha).trans yes⟩,fun i hi => unique _ ⟨hi.1,(e _ hi.1).symm.trans hi.2⟩⟩
  refine ⟨realBits b,f,⟨maps,fun a h => orient.outside _ h,fun a => (step.unwrap_faults orient a).1,
    singleton,kept,fun g hg gone a ha =>
      (agrees_old_marks orient _ ⟨_,hg,ha⟩).trans (changed g hg gone a ha).symm⟩,
    step.orient_gate act refs pos peak proj _ maps ?_⟩
  intro v s hs yes
  obtain ⟨i,l,_,_⟩ := T.mem_sites X.A hs
  have eq := single.unique ⟨T.fresh_of_left l,yes⟩ ⟨hp,on⟩
  have mem : p ∈ T.groupPart i := by rw [T.group_real l,Finset.mem_singleton]; exact eq.symm
  have e : i = j := by
    by_contra ne
    exact Finset.disjoint_left.mp (T.group_apart i j ne) mem part
  subst i
  have first := orient.start
  rw [l] at first
  exact first.symm

end Step
end TriangleFree.Search.Position
