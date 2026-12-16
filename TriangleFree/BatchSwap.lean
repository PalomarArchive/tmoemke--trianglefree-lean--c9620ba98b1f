-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchDisjoint

@[expose] public section

/-!
Transport a round to another layout that agrees on its trace.
For disjoint successive rounds we can do this in either direction
and obtain the same layout with the two rounds interchanged.
-/
namespace TriangleFree.Search.Layout.Round
open scoped Classical
noncomputable section
variable {P : Type*} {L M : Layout P} {k j : ℕ} (T : L.Round k)

def rebase (M : Layout P)
    (centers : ∀ i g, T.visit i = some g → g ∈ M.groups)
    (mates : ∀ p, ¬T.away p → M.mate (.inl p) = L.mate (.inl p)) : M.Round k where
  C := ⟨T.C.left,T.C.right,T.C.left_inj,T.C.right_inj,T.C.separate,by
    intro i
    refine Eq.trans ?_ (T.C.wire i)
    cases h : T.visit i with
    | none =>
      obtain ⟨p,q,_,r⟩ := T.real i h
      rw [r]
      exact mates q (fun off => (off i).2 r.symm)
    | some g =>
      obtain ⟨old,_,_,q,hq,_,r⟩ := T.center i g h
      have now : M.marked q := ⟨g,centers i g h,hq⟩
      have prev : L.marked q := ⟨g,old,hq⟩
      simp only [r,mate,ite_eq_left now,ite_eq_left prev]⟩
  visit := T.visit
  real := T.real
  center i g h := ⟨centers _ _ h,(T.center i g h).2⟩
  once := T.once

variable [Fintype P]

theorem mate_stays (pos : 0 < k) {p : P} (away : T.away p) :
    (T.next pos).mate (.inl p) = L.mate (.inl p) := by
  have same : (T.next pos).marked p ↔ L.marked p := by
    constructor
    · rintro ⟨g,hg,hp⟩
      rcases (T.mem_next pos).mp hg with rfl | old
      · obtain ⟨i,hi⟩ := T.mem_fresh.mp hp
        cases v : T.visit i with
        | none =>
          obtain ⟨r,_,l,_⟩ := T.real i v
          rw [T.group_real l,Finset.mem_singleton] at hi
          exact ((away i).1 ((congrArg Sum.inl hi).trans l.symm)).elim
        | some g =>
          rw [T.group_center v] at hi
          exact ⟨g,(T.center i g v).1,(Finset.mem_filter.mp hi).1⟩
      exact ⟨_,(T.mem_untouched.mp old).1,hp⟩
    rintro ⟨g,hg,hp⟩
    by_cases keep : ∀ i, T.visit i ≠ some g
    · exact ⟨g,(T.mem_next pos).mpr (.inr (T.mem_untouched.mpr ⟨hg,keep⟩)),hp⟩
    obtain ⟨i,h⟩ := not_forall.mp keep
    refine ⟨_,(T.mem_next pos).mpr (.inl rfl),T.mem_fresh.mpr ⟨i,?_⟩⟩
    rw [T.group_center (not_not.mp h)]
    exact Finset.mem_filter.mpr ⟨hp,away⟩
  have wireEq : (T.next pos).wire p = L.wire p := ite_eq_left away
  simp only [mate,same,wireEq]

def SameVisit (S : M.Round k) :=
  T.C.left = S.C.left ∧ T.C.right = S.C.right ∧ T.visit = S.visit

end
end TriangleFree.Search.Layout.Round
