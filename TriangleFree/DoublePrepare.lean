-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Absorption

@[expose] public section

/-!
Prescribe changes at old center copies without imposing any equations
on a chosen collection of untouched centers. The changes still sum to
zero at every absorbed center. Thus its frozen charge can cancel.
-/
namespace TriangleFree.Search.Layout.Round
open scoped Classical

variable {P : Type*} [Fintype P] {L : Layout P} {k : ℕ} (T : L.Round k)

theorem prepare_any {E : Finset (Finset P)} {x y : P → ℤ}
    (wire : ∀ p, y p = y (T.wire p))
    (sum : ∀ g ∈ T.untouched, g ∉ E → ∑ p ∈ g, y p = 0)
    (lift : T.Lifted x y) :
    ∃ c : P → ℤ, (∀ g ∈ L.groups, g ∉ E ∨ g ∉ T.untouched → ∑ p ∈ g, c p = 0) ∧
      (∀ p, ¬L.marked p → c p = 0) ∧
      (∀ z, T.off z → Sum.elim x c z = Sum.elim x c (L.mate z)) ∧
      ∀ i, Even (Sum.elim x c (T.C.left i) - Sum.elim x c (T.C.right i) - T.amounts y i) := by
  refine ⟨T.compensate y,?_,fun p hp => by simp [compensate,hp],?_,?_⟩
  · intro g hg need
    by_cases used : ∃ i, T.visit i = some g
    · obtain ⟨i,hi⟩ := used
      exact T.compensate_sum y hi
    have old : g ∈ T.untouched := Finset.mem_filter.mpr ⟨hg,not_exists.mp used⟩
    exact (Finset.sum_congr rfl fun p hp =>
      T.compensate_away y ⟨g,hg,hp⟩ (T.untouched_away old hp)).trans
        (sum g old (need.resolve_right (not_not_intro old)))
  · rintro (p | p) off
    · change T.away p at off
      by_cases marked : L.marked p
      · simp [mate,marked,lift.1 p off,T.compensate_away y marked off]
      have eq := wire p
      rw [Layout.Round.wire,ite_eq_left off] at eq
      simp only [mate,ite_eq_right marked,Sum.elim_inl,lift.1 p off,
        lift.1 _ ((T.away_wire p).mpr off),eq]
    by_cases marked : L.marked p
    · have h := (T.away_clone marked).mpr off
      simp [mate,marked,T.compensate_away y marked h,lift.1 p h]
    simp [mate,marked]
  intro i
  cases e : T.visit i with
  | none =>
    obtain ⟨p,q,hl,hr⟩ := T.real i e
    rw [hl,hr,amounts,T.group_real hl,Finset.sum_singleton]
    exact (lift.2 i p q hl hr).1
  | some g =>
    obtain ⟨hg,p,hp,q,hq,hl,hr⟩ := T.center i g e
    simp only [hl,hr,Sum.elim_inr,T.compensate_left y ⟨g,hg,hp⟩ hl,
      T.compensate_right y ⟨g,hg,hq⟩ hr,sub_zero]
    exact ⟨-T.amounts y i, by rw [sub_eq_add_neg]⟩

theorem prepare_open {E : Finset (Finset P)} {x y : P → ℤ}
    (wire : ∀ p, y p = y (T.wire p))
    (sum : ∀ g ∈ T.untouched, g ∉ E → ∑ p ∈ g, y p = 0)
    (lift : T.Lifted x y) :
    ∃ c : P → ℤ, (∀ g ∈ L.groups, g ∉ E → ∑ p ∈ g, c p = 0) ∧
      (∀ p, ¬L.marked p → c p = 0) ∧
      (∀ z, T.off z → Sum.elim x c z = Sum.elim x c (L.mate z)) ∧
      ∀ i, Even (Sum.elim x c (T.C.left i) - Sum.elim x c (T.C.right i) - T.amounts y i) := by
  obtain ⟨c,hs,rest⟩ := T.prepare_any wire sum lift
  exact ⟨c,fun g hg h => hs g hg (.inl h),rest⟩

end TriangleFree.Search.Layout.Round
