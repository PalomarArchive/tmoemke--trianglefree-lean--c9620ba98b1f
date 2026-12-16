-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchSwap

@[expose] public section

/-!
The two orders have the same ordinary wires and the same active
centers. This is a statement about layouts, with no assumptions on
the signs of prices at the intermediate cut.
-/
namespace TriangleFree.Search.Layout.Round
open scoped Classical
variable {P : Type*} {L M : Layout P} {k j : ℕ}

private theorem same_layout (e : L.wire = M.wire) (h : L.groups = M.groups) : L = M := by
  cases L
  cases M
  simp only at e h
  subst_vars
  rfl

variable [Fintype P] (T : L.Round k)

theorem swap_with (S : M.Round j) (p : 0 < k) (q : 0 < j) (layout : M = T.next p)
    (stay : T.fresh ∈ S.untouched)
    (apart : ∀ a, ¬ S.away a → T.away a) :
    ∃ (R : L.Round j) (Q : (R.next q).Round k), S.SameVisit R ∧ T.SameVisit Q ∧
      R.fresh ∈ Q.untouched ∧ Q.next p = S.next q := by
  subst M
  have old (i g) (h : S.visit i = some g) : g ∈ T.untouched := by
    refine ((T.mem_next p).mp (S.center _ _ h).1).resolve_left ?_
    intro e
    subst g
    exact (S.mem_untouched.mp stay).2 i h
  let R := S.rebase L (fun i g h => (T.mem_untouched.mp (old i g h)).1)
    (fun a h => (T.mate_stays p (apart a h)).symm)
  have prev (i g) (h : T.visit i = some g) : g ∈ R.untouched := by
    refine R.mem_untouched.mpr ⟨(T.center i g h).1,fun a ha => ?_⟩
    exact (T.mem_untouched.mp (old a g ha)).2 i h
  have avoid (a) (h : ¬T.away a) : R.away a := not_not.mp (mt (apart a) h)
  let Q := T.rebase (R.next q) (fun i g h => (R.mem_next q).mpr (.inr (prev i g h)))
    (fun a h => R.mate_stays q (avoid a h))
  have keep : ∀ i, T.visit i ≠ some R.fresh := by
    intro i h
    have dj := R.fresh_apart (prev i _ h)
    obtain ⟨a,ha⟩ := R.fresh_nonempty q
    exact Finset.disjoint_left.mp dj ha ha
  refine ⟨R,Q,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,
    Q.mem_untouched.mpr ⟨(R.mem_next q).mpr (.inl rfl),keep⟩,same_layout ?_ ?_⟩
  · funext a
    change (if T.away a then (if S.away a then L.wire a else a) else a) =
      (if S.away a then (if T.away a then L.wire a else a) else a)
    split_ifs <;> rfl
  ext g
  rw [Q.mem_next p,S.mem_next q,Q.mem_untouched,S.mem_untouched,R.mem_next q,
    T.mem_next p,R.mem_untouched,T.mem_untouched]
  change (g = T.fresh ∨ (g = R.fresh ∨ g ∈ L.groups ∧ ∀ i, R.visit i ≠ some g) ∧
    ∀ i, T.visit i ≠ some g) ↔ (g = R.fresh ∨
      (g = T.fresh ∨ g ∈ L.groups ∧ ∀ i, T.visit i ≠ some g) ∧ ∀ i, R.visit i ≠ some g)
  by_cases e : g = T.fresh
  · subst g
    exact iff_of_true (.inl rfl) (.inr ⟨.inl rfl,(S.mem_untouched.mp stay).2⟩)
  by_cases f : g = R.fresh
  · subst g
    exact iff_of_true (.inr ⟨.inl rfl,keep⟩) (.inl rfl)
  simp only [e,f,false_or,and_assoc]
  exact and_congr_right fun _ => and_comm

end TriangleFree.Search.Layout.Round

namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V Z : Position W D K} {π : Fin n → Finset (GateKey m)}
    {T : X.L.Round k} {S : Y.L.Round l} {r s : Port n m}
    {q : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}

theorem Step.swap_vanishing (step : X.Step T Y r) (next : Y.Step S V s)
    (tail : V.GateStack π Z) (funds : Z.FundedRows) (act : Active Z.L Z.S Z.G q A c)
    (zero : (Z.refresh act).payment.fee (T.newRow X.B X.A X.c) = 0) :
    ∃ (R : X.L.Round l) (Q : (R.next next.pos).Round k), S.SameVisit R ∧ T.SameVisit Q ∧
      R.fresh ∈ Q.untouched ∧ Q.next step.pos = V.L := by
  rw [next.layout]
  have mid : Y.GateStack π Y := .start
  apply T.swap_with S step.pos next.pos step.layout
    (step.vanishing_untouched mid next tail funds act zero)
  rintro ⟨v,i⟩ used
  by_contra h
  obtain ⟨a,ha,ea⟩ := step.site_of_used h
  obtain ⟨b,hb,eb⟩ := next.site_of_used used
  obtain ⟨e,f,g,j⟩ := step.vanishing_apart mid next tail funds act zero v a ha b hb
  rcases ea with rfl | rfl
  · exact eb.elim e f
  exact eb.elim g j

end TriangleFree.Search.Position
