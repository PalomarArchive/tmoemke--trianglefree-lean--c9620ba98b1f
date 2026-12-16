-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Incidence

@[expose] public section

/-!
Preliminary changes at all old centers. At each absorbed center the
surviving marks retain their changes. Put the negative of their sum
at the first visited port and zero at the second. The later correction
on the cycle can then change these two entries by opposite amounts.
-/
namespace TriangleFree.Search.Layout.Round
open scoped Classical
noncomputable section

variable {P : Type*} [Fintype P] {L : Layout P} {k : ℕ} (T : L.Round k)

def compensate (y : P → ℤ) (p : P) : ℤ :=
  if L.marked p then
    if T.away p then y p
    else ∑ i, if T.C.left i = .inr p then -T.amounts y i else 0
  else 0

theorem compensate_away (y : P → ℤ) {p : P} (hm : L.marked p) (h : T.away p) :
    T.compensate y p = y p := by
  simp [compensate,hm,h]

theorem compensate_left (y : P → ℤ) {i : Fin k} {p : P} (hm : L.marked p)
    (hl : T.C.left i = .inr p) : T.compensate y p = -T.amounts y i := by
  have no : ¬T.away p := fun h => ((T.away_clone hm).mp h i).1 hl.symm
  have iff' (j : Fin k) : T.C.left j = .inr p ↔ j = i := by
    rw [← hl,T.C.left_inj.eq_iff]
  simp [compensate,hm,no,iff']

theorem compensate_right (y : P → ℤ) {i : Fin k} {p : P} (hm : L.marked p)
    (hr : T.C.right i = .inr p) : T.compensate y p = 0 := by
  have no : ¬T.away p := fun h => ((T.away_clone hm).mp h i).2 hr.symm
  have ne (j : Fin k) : T.C.left j ≠ .inr p := by rw [← hr]; exact T.C.separate j i
  simp [compensate,hm,no,ne]

omit [Fintype P] in
private theorem other_left {g : Finset P} {i : Fin k} (h : T.visit i = some g)
    {p a : P} (hp : p ∈ g) (ha : T.C.left i = .inr a) (ne : p ≠ a) (j : Fin k) :
    T.C.left j ≠ .inr p := by
  intro eq
  cases e : T.visit j with
  | none =>
    obtain ⟨_,_,hl,_⟩ := T.real j e
    simp [hl] at eq
  | some g' =>
    obtain ⟨hg',u,hu,_,_,hl,_⟩ := T.center j g' e
    have same : g = g' := by
      by_contra diff
      have ep : p = u := Sum.inr.inj (eq.symm.trans hl)
      exact Finset.disjoint_left.mp (L.apart _ (T.center i g h).1 _ hg' diff) hp (ep ▸ hu)
    have ji := T.once j i g' e (by rw [h,same])
    subst j
    exact ne (Sum.inr.inj (eq.symm.trans ha))

theorem compensate_sum (y : P → ℤ) {g : Finset P} {i : Fin k} (h : T.visit i = some g) :
    ∑ p ∈ g, T.compensate y p = 0 := by
  obtain ⟨hg,a,mem,_,_,hl,_⟩ := T.center i g h
  have eq (p) (hp : p ∈ g) : T.compensate y p =
      (if T.away p then y p else 0) + (if p = a then -T.amounts y i else 0) := by
    have hm : L.marked p := ⟨g,hg,hp⟩
    by_cases ne : p = a
    · subst p
      have no : ¬T.away a := fun e => ((T.away_clone hm).mp e i).1 hl.symm
      simp [T.compensate_left y hm hl,no]
    simp [compensate,hm,ne,T.other_left h hp hl ne]
  rw [Finset.sum_congr rfl eq,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_ite_eq',ite_eq_left mem,amounts,T.group_center h,add_neg_cancel]

theorem compensate_centered {y : P → ℤ} (hy : T.After y) : L.Centered (T.compensate y) := by
  refine ⟨?_,fun p hp => by simp [compensate,hp]⟩
  intro g hg
  by_cases used : ∃ i, T.visit i = some g
  · obtain ⟨i,hi⟩ := used
    exact T.compensate_sum y hi
  have old : g ∈ T.untouched := Finset.mem_filter.mpr ⟨hg,not_exists.mp used⟩
  exact (Finset.sum_congr rfl fun p hp =>
    T.compensate_away y ⟨g,hg,hp⟩ (T.untouched_away old hp)).trans (hy.2.1 g old)

/-- The preliminary lift balances every old center and every wire
off the trace. Each visit has the parity prescribed by its part of
the new row, including a part with no surviving mark. -/
theorem prepare {x y : P → ℤ} (hy : T.After y) (lift : T.Lifted x y) :
    ∃ c : P → ℤ, L.Centered c ∧
      (∀ z, T.off z → Sum.elim x c z = Sum.elim x c (L.mate z)) ∧
      ∀ i, Even (Sum.elim x c (T.C.left i) - Sum.elim x c (T.C.right i) - T.amounts y i) := by
  refine ⟨T.compensate y,T.compensate_centered hy,?_,?_⟩
  · rintro (p | p) off
    · change T.away p at off
      by_cases marked : L.marked p
      · simp [mate,marked,lift.1 p off,T.compensate_away y marked off]
      have eq := hy.1 p
      rw [wire,ite_eq_left off] at eq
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

end
end TriangleFree.Search.Layout.Round
