-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExposePath

@[expose] public section

/-!
When the outermost fee reaches zero, keep the current prices of
untouched groups and add back the frozen part. These prices are
legal on the actual predecessor layout, including absorbed groups
that left no inherited marks.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {q : Port n m → ℝ} (funds : Funded Y.L q) (zero : q r = 0)
include step

theorem untouched_group {g : Finset (Port n m)} (hg : g ∈ T.untouched) :
    g ∈ Y.L.groups := by
  rw [step.layout]
  exact (T.mem_next step.pos).mpr (.inr hg)

theorem old_mark_outside {p : Port n m} (hp : X.L.marked p) (away : T.away p) :
    Y.L.marked p := by
  obtain ⟨g,hg,mem⟩ := hp
  by_cases kept : ∀ i, T.visit i ≠ some g
  · exact ⟨_,step.untouched_group (T.mem_untouched.mpr ⟨hg,kept⟩),mem⟩
  obtain ⟨i,hi⟩ := not_forall.mp kept
  refine ⟨_,step.fresh_group,T.mem_fresh.mpr ⟨i,?_⟩⟩
  rw [T.group_center (not_not.mp hi)]
  exact Finset.mem_filter.mpr ⟨mem,away⟩

include funds zero

theorem fresh_zero {p : Port n m} (h : p ∈ T.fresh) : q p = 0 :=
  ((Y.L.legal_iff.mp funds.legal).1 _ step.fresh_group _ h _ step.root).trans zero

theorem hidden_zero (p : Port n m) (used : ¬T.away p) : q p = 0 := by
  by_cases mark : Y.L.marked p
  · obtain ⟨g,hg,hp⟩ := mark
    rw [step.layout] at hg
    rcases (T.mem_next step.pos).mp hg with rfl | old
    · exact step.fresh_zero funds zero hp
    exact (used (T.untouched_away old hp)).elim
  have eq : Y.L.wire p = p := by rw [step.layout]; exact ite_eq_right used
  have h := (Y.L.legal_iff.mp funds.legal).2 p mark
  rw [eq] at h
  linarith

theorem absorbed_zero {g : Finset (Port n m)}
    (hg : g ∈ X.L.groups) (gone : g ∉ T.untouched) {p : Port n m} (hp : p ∈ g) :
    q p = 0 := by
  by_cases away : T.away p
  · have hit : ¬∀ i, T.visit i ≠ some g :=
      fun h => gone (T.mem_untouched.mpr ⟨hg,h⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hit
    refine step.fresh_zero funds zero (T.mem_fresh.mpr ⟨i,?_⟩)
    rw [T.group_center (not_not.mp hi)]
    exact Finset.mem_filter.mpr ⟨hp,away⟩
  exact step.hidden_zero funds zero p away

theorem reopen_funds : Funded X.L (X.p - Y.p + q) := by
  have constant (g) (hg : g ∈ X.L.groups) (a) (ha : a ∈ g) (b) (hb : b ∈ g) :
      q a = q b := by
    by_cases kept : g ∈ T.untouched
    · exact (Y.L.legal_iff.mp funds.legal).1 _ (step.untouched_group kept) _ ha _ hb
    rw [step.absorbed_zero funds zero hg kept ha, step.absorbed_zero funds zero hg kept hb]
  have skew (a) (off : ¬X.L.marked a) : q (X.L.wire a) = -q a := by
    by_cases away : T.away a
    · have unmarked : ¬Y.L.marked a := by
        rintro ⟨g,hg,ha⟩
        rw [step.layout] at hg
        rcases (T.mem_next step.pos).mp hg with rfl | old
        · obtain ⟨i,hi⟩ := T.mem_fresh.mp ha
          cases h : T.visit i with
          | none =>
            obtain ⟨p,_,hl,_⟩ := T.real i h
            rw [T.group_real hl,Finset.mem_singleton] at hi
            exact (away i).1 ((congrArg Sum.inl hi).trans hl.symm)
          | some f =>
            rw [T.group_center h] at hi
            exact off ⟨_,(T.center i f h).1,(Finset.mem_filter.mp hi).1⟩
        exact off ⟨_,(T.mem_untouched.mp old).1,ha⟩
      have eq : Y.L.wire a = X.L.wire a := by rw [step.layout]; exact ite_eq_left away
      rw [← eq]
      exact (Y.L.legal_iff.mp funds.legal).2 a unmarked
    rw [step.hidden_zero funds zero a away,
      step.hidden_zero funds zero _ (mt (T.away_wire a).mp away),neg_zero]
  refine ⟨X.L.legal_add step.prices.old.legal (X.L.legal_of_constant constant skew),?_⟩
  intro a ha
  refine add_nonneg (step.prices.old.nonneg a ha) ?_
  by_cases away : T.away a
  · exact funds.nonneg a (step.old_mark_outside ha away)
  exact (step.hidden_zero funds zero _ away).ge

theorem reopen_score : X.layer T Y q = shift X.G (X.p - Y.p + q) := by
  funext v Z
  change shift X.G (X.p - Y.p) v Z + priceScore q v (T.proj X.A v Z) = _
  rw [T.price_outside X.A q (step.hidden_zero funds zero),← shift_add]
  rfl

theorem reopen_price {g : Finset (Port n m)} (hg : g ∈ X.L.groups)
    {p : Port n m} (hp : p ∈ g) :
    (X.p - Y.p + q) p = if g ∈ T.untouched then q p else X.p p := by
  classical
  by_cases old : g ∈ T.untouched
  · have no : p ∉ T.fresh := fun h => Finset.disjoint_left.mp (T.fresh_apart old) h hp
    simp [old,step.prices.keep p (T.untouched_away old hp) no]
  rw [ite_eq_right old,Pi.add_apply,Pi.sub_apply,step.absorbed_zero funds zero hg old hp,
    step.absorbed_zero Y.now.funds (step.prices.fresh r step.root) hg old hp,
    sub_zero,add_zero]

end TriangleFree.Search.Position.Step
