-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchOrient

@[expose] public section

/-! Restore all incidence bits of a disappearing layer while
retaining the set of old maximizing lifts in the prescribed fiber. -/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {T : X.L.Round k} {r : Port n m}
    {q : Port n m → ℝ} {A U : Assignment n m} {c : Port n m → Bool}

namespace Step
variable (step : X.Step T Y r)
include step

theorem batch_lift (act : Active Y.L Y.S Y.G q A c)
    (top : ∀ v, MaxWord (D v) (Z.paid v) (U v))
    (rev : ∀ v C, MaxWord (D v) (Z.paid v) C → Y.B.f v C = Y.B.project U v →
      ∀ s ∈ T.sites X.A v, Y.B.project U v s.i = false →
        ∃ C', MaxWord (D v) (Z.paid v) C' ∧ X.B.f v C' = flip (X.B.f v C) s.i s.j)
    (eq : Y.B.project U = A)
    (single : ∃! p, p ∈ T.fresh ∧ A p.1 p.2 = true) :
    ∃ B f, Reopened (X := X) T Y A c B f ∧
      ∃ V, (∀ v, MaxWord (D v) (Z.paid v) (V v)) ∧ X.B.project V = B ∧ Y.B.project V = A := by
  subst A
  let V := X.B.project U
  have proj : T.project X.A V = Y.B.project U := step.projection U
  obtain ⟨p,hp,on⟩ := single.exists
  obtain ⟨j,part⟩ := T.mem_fresh.mp hp
  obtain ⟨b,orient⟩ := step.orient_hit (Y.B.project U) V j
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
    ?_⟩
  suffices fixed : ∀ v, ∀ s ∈ T.sites X.A v, Y.B.project U v s.i = true →
      X.B.project U v s.i = realBits b v s.i by
    choose R peak projects using step.orient_fixed_fiber top rev maps fixed
    have old : X.B.project R = realBits b := funext projects
    exact ⟨R,peak,old,by rw [← step.projection,old,maps]⟩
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
