-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Tariff
public import TriangleFree.RoundNext

@[expose] public section

/-!
When a center is absorbed we freeze its entire charge, including
the part on inherited marks. We retain the prices of surviving
ordinary wires and the charges of untouched centers.
-/
namespace TriangleFree.Search.Layout.Round
open scoped Classical

variable {P : Type*} [Fintype P] {L : Layout P} {k : ℕ} (T : L.Round k)

theorem split (pos : 0 < k) {p : P → ℝ} (hp : L.Legal p) :
    ∃ q, L.Legal (p-q) ∧ (T.next pos).Legal q ∧ (∀ a, ¬T.away a → q a = 0) ∧
      (∀ a ∈ T.fresh, q a = 0) ∧ ∀ a, T.away a → a ∉ T.fresh → q a = p a := by
  let q (a : P) := if T.away a ∧ a ∉ T.fresh then p a else 0
  have hide (a) (no : ¬T.away a) : q a = 0 := ite_eq_right (fun h => no h.1)
  have fresh (a) (mem : a ∈ T.fresh) : q a = 0 := ite_eq_right (fun h => h.2 mem)
  have keep (a) (away : T.away a) (no : a ∉ T.fresh) : q a = p a := ite_eq_left ⟨away,no⟩
  have kept {g} (hg : g ∈ T.untouched) {a} (ha : a ∈ g) : q a = p a :=
    keep a (T.untouched_away hg ha) (fun h => Finset.disjoint_left.mp (T.fresh_apart hg) h ha)
  have frozen {g} (hg : g ∈ L.groups) (gone : g ∉ T.untouched) {a} (ha : a ∈ g) :
      q a = 0 := by
    by_cases away : T.away a
    · have absorbed : ¬∀ i, T.visit i ≠ some g := fun all =>
        gone (Finset.mem_filter.mpr ⟨hg,all⟩)
      obtain ⟨i,hi⟩ := not_forall.mp absorbed
      apply fresh a
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
      rw [T.group_center (not_not.mp hi)]
      exact Finset.mem_filter.mpr ⟨ha,away⟩
    exact hide a away
  obtain ⟨eq,skew⟩ := L.legal_iff.mp hp
  have anti (a) (no : ¬L.marked a) : q (L.wire a) = -q a := by
    by_cases away : T.away a
    · have unused (b) (h : T.away b) (off : ¬L.marked b) : b ∉ T.fresh := by
        intro mem
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp mem
        cases e : T.visit i with
        | none =>
          obtain ⟨r,s,hl,_⟩ := T.real i e
          rw [T.group_real hl,Finset.mem_singleton] at hi
          exact (h i).1 ((congrArg Sum.inl hi).trans hl.symm)
        | some g =>
          rw [T.group_center e] at hi
          exact off ⟨g,(T.center i g e).1,(Finset.mem_filter.mp hi).1⟩
      have off : ¬L.marked (L.wire a) :=
        fun e => no ((L.inv a).symm.trans (L.marked_fixed e) ▸ e)
      have away' := (T.away_wire a).mpr away
      rw [keep a away (unused _ away no),keep _ away' (unused _ away' off),skew a no]
    rw [hide a away,hide _ (mt (T.away_wire a).mp away),neg_zero]
  have same (g) (hg : g ∈ L.groups) (a) (ha : a ∈ g) (b) (hb : b ∈ g) : q a = q b := by
    by_cases live : g ∈ T.untouched
    · rw [kept live ha,kept live hb,eq g hg a ha b hb]
    rw [frozen hg live ha,frozen hg live hb]
  refine ⟨q,L.legal_sub hp (L.legal_of_constant same anti),
    (T.next pos).legal_of_constant ?_ ?_,hide,fresh,keep⟩
  · intro g hg a ha b hb
    change g ∈ insert T.fresh T.untouched at hg
    rcases Finset.mem_insert.mp hg with rfl | live
    · rw [fresh _ ha,fresh _ hb]
    exact same g (Finset.mem_filter.mp live).1 a ha b hb
  intro a no
  change q (T.wire a) = -q a
  by_cases away : T.away a
  · rw [wire,ite_eq_left away]
    by_cases old : L.marked a
    · rw [L.marked_fixed old]
      obtain ⟨g,hg,ha⟩ := old
      have gone : g ∉ T.untouched := fun e =>
        no ⟨g,Finset.mem_insert_of_mem e,ha⟩
      rw [frozen hg gone ha,neg_zero]
    exact anti a old
  rw [wire,ite_eq_right away,hide a away,neg_zero]

end TriangleFree.Search.Layout.Round
