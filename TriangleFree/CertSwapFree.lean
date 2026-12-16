-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapVisit
public import TriangleFree.CertBase

@[expose] public section

/-!
The support of a frozen adjustment contains all absorbed marks, even
those inherited without a visit. These supports are disjoint for two
rounds whose traces are disjoint and where the earlier center survives.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

variable {n m k j : ℕ} {L M : Layout (Port n m)} {T : L.Round k}
    {S : M.Round j} {p : Port n m} {g : Finset (Port n m)}

def Clear (T : L.Round k) (p : Port n m) := T.away p ∧ p ∉ T.fresh

theorem SameVisit.clear {U : M.Round k} (h : T.SameVisit U) (p) :
    T.Clear p ↔ U.Clear p := by
  unfold Clear
  rw [h.away,h.fresh]

theorem clear_untouched (T : L.Round k) (live : g ∈ T.untouched) (hp : p ∈ g) :
    T.Clear p := ⟨T.untouched_away live hp,fun e =>
      Finset.disjoint_left.mp (T.fresh_apart live) e hp⟩

theorem touched_full (T : L.Round k) (live : g ∈ L.groups) (lost : g ∉ T.untouched)
    (hp : p ∈ g) : ¬T.Clear p := by
  intro ok
  have hit : ¬∀ i, T.visit i ≠ some g := fun h => lost (T.mem_untouched.mpr ⟨live,h⟩)
  obtain ⟨i,hi⟩ := not_forall.mp hit
  apply ok.2
  refine T.mem_fresh.mpr ⟨i,?_⟩
  rw [T.group_center (not_not.mp hi)]
  exact Finset.mem_filter.mpr ⟨hp,ok.1⟩

theorem clear_either (T : L.Round k) (S : M.Round j) (pos : 0 < k)
    (layout : M = T.next pos) (stay : T.fresh ∈ S.untouched)
    (apart : ∀ a, ¬ S.away a → T.away a) (p) : T.Clear p ∨ S.Clear p := by
  by_cases member : p ∈ T.fresh
  · exact .inr (S.clear_untouched stay member)
  by_cases away : T.away p
  · exact .inl ⟨away,member⟩
  have off : S.away p := not_not.mp (mt (apart p) away)
  refine .inr ⟨off,fun h => ?_⟩
  obtain ⟨i,hi⟩ := S.mem_fresh.mp h
  cases v : S.visit i with
  | none =>
    obtain ⟨a,_,hl,_⟩ := S.real i v
    rw [S.group_real hl,Finset.mem_singleton] at hi
    exact (off i).1 ((congrArg Sum.inl hi).trans hl.symm)
  | some g =>
    have old := (S.center i g v).1
    rw [layout] at old
    rw [S.group_center v] at hi
    have mem := (Finset.mem_filter.mp hi).1
    rcases (T.mem_next pos).mp old with rfl | kept
    · exact member mem
    exact away (T.untouched_away kept mem)

theorem funded_before (T : L.Round k) (pos : 0 < k) (layout : M = T.next pos)
    {q : Port n m → ℝ} (funds : Funded M q)
    (zero : ∀ a, ¬T.Clear a → q a = 0) : Funded L q := by
  subst M
  obtain ⟨same,skew⟩ := (T.next pos).legal_iff.mp funds.legal
  refine ⟨L.legal_of_constant ?_ ?_,?_⟩
  · intro g hg a ha b hb
    by_cases old : g ∈ T.untouched
    · exact same g ((T.mem_next pos).mpr (.inr old)) a ha b hb
    rw [zero a (T.touched_full hg old ha),zero b (T.touched_full hg old hb)]
  · intro a off
    by_cases away : T.away a
    · have free : ¬(T.next pos).marked a := by
        intro live
        have e := T.mate_stays pos away
        simp [mate,live,off] at e
      have e : (T.next pos).wire a = L.wire a := ite_eq_left away
      rw [← e]
      exact skew a free
    rw [zero a (fun h => away h.1),zero _ (fun h => away ((T.away_wire a).mp h.1)),neg_zero]
  rintro a ⟨g,hg,ha⟩
  by_cases old : g ∈ T.untouched
  · exact funds.nonneg a ⟨g,(T.mem_next pos).mpr (.inr old),ha⟩
  exact (zero _ (T.touched_full hg old ha)).ge

namespace Retains
variable {p q : Port n m → ℝ} {h : 0 < k}

theorem dropped (split : T.Retains h p q) (a) (gone : ¬T.Clear a) : q a = 0 := by
  by_cases away : T.away a
  · exact split.fresh a (not_not.mp fun e => gone ⟨away,e⟩)
  exact split.hidden _ away

theorem uncharged (split : T.Retains h p q) (a) (off : T.Clear a) : (p-q) a = 0 :=
  sub_eq_zero.mpr (split.keep a off.1 off.2).symm

end Retains
end TriangleFree.Search.Layout.Round
