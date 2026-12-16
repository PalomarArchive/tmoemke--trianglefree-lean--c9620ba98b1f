-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RoundNext
public import TriangleFree.Project

@[expose] public section

/-!
Installing the selected word at the new center. Every surviving
mark of an absorbed center is zero, since the selected singleton
was consumed by the turn. All other centers keep their old word.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

section
variable {P : Type*} [Fintype P] {k : ℕ} {L : Layout P} (T : L.Round k)

theorem mem_fresh {p : P} : p ∈ T.fresh ↔ ∃ i, p ∈ T.groupPart i := by
  simp [fresh]

theorem mem_next (pos : 0 < k) {g : Finset P} :
    g ∈ (T.next pos).groups ↔ g = T.fresh ∨ g ∈ T.untouched :=
  Finset.mem_insert

omit [Fintype P] in
theorem mem_untouched {g : Finset P} : g ∈ T.untouched ↔
    g ∈ L.groups ∧ ∀ i, T.visit i ≠ some g := Finset.mem_filter

end

variable {n m k : ℕ} {L : Layout (Port n m)} (T : L.Round k)

theorem install_zero (A : Assignment n m)
    (gate : ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q → p.1 = q.1)
    (c : Port n m → Bool)
    (single : ∀ g ∈ L.groups, ∃! p, p ∈ g ∧ c p = true)
    (turn : ∀ i p q, T.C.left i = .inr p → T.C.right i = .inr q → c p ≠ c q)
    (survive : ∀ g ∈ L.groups, ∀ p ∈ g, T.away p → A p.1 p.2 = c p) :
    ∀ p ∈ T.fresh, T.project A A p.1 p.2 = false := by
  intro p hp
  obtain ⟨i,mem⟩ := T.mem_fresh.mp hp
  cases h : T.visit i with
  | none =>
    obtain ⟨u,v,hl,hr⟩ := T.real i h
    rw [T.group_real hl,Finset.mem_singleton] at mem
    subst p
    exact T.mark_zero A gate i hl hr
  | some g =>
    obtain ⟨hg,u,hu,v,hv,hl,hr⟩ := T.center i g h
    rw [T.group_center h,Finset.mem_filter] at mem
    have away := (T.away_clone ⟨g,hg,mem.1⟩).mp mem.2
    rw [T.project_outside A A p mem.2,survive g hg p mem.1 mem.2]
    apply Bool.eq_false_iff.mpr
    intro active
    have unique (q) (hq : q ∈ g) (bit : c q = true) : p = q :=
      (single g hg).unique ⟨mem.1,active⟩ ⟨hq,bit⟩
    by_cases hit : c u = true
    · exact (away i).1 (by rw [unique u hu hit,hl])
    have hit' : c v = true := Bool.eq_true_of_not_eq_false fun hv' =>
      turn i u v hl hr ((Bool.eq_false_iff.mpr hit).trans hv'.symm)
    exact (away i).2 (by rw [unique v hv hit',hr])

theorem install_center (pos : 0 < k) (A : Assignment n m)
    (gate : ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q → p.1 = q.1)
    (c : Port n m → Bool)
    (single : ∀ g ∈ L.groups, ∃! p, p ∈ g ∧ c p = true)
    (turn : ∀ i p q, T.C.left i = .inr p → T.C.right i = .inr q → c p ≠ c q)
    (survive : ∀ g ∈ L.groups, ∀ p ∈ g, T.away p → A p.1 p.2 = c p)
    (r : Port n m) (hr : r ∈ T.fresh) :
    ∃ c' : Port n m → Bool, (∀ g ∈ (T.next pos).groups, ∃! p, p ∈ g ∧ c' p = true) ∧
      (∀ p, (T.next pos).marked p → (T.project A A p.1 p.2 ≠ c' p ↔ p = r)) ∧
      ∀ g ∈ T.untouched, ∀ p ∈ g, c' p = c p := by
  let c' (p : Port n m) := if p ∈ T.fresh then decide (p = r) else c p
  have keep (g) (hg : g ∈ T.untouched) (p) (hp : p ∈ g) : c' p = c p :=
    ite_eq_right fun h => Finset.disjoint_left.mp (T.fresh_apart hg) h hp
  refine ⟨c',?_,?_,keep⟩
  · intro g hg
    rcases (T.mem_next pos).mp hg with rfl | old
    · refine ⟨r,⟨hr,by simp [c',hr]⟩,?_⟩
      rintro p ⟨hp,bit⟩
      simpa only [c',ite_eq_left hp,decide_eq_true_eq] using bit
    obtain ⟨a,⟨ha,bit⟩,uniq⟩ := single g (T.mem_untouched.mp old).1
    exact ⟨a,⟨ha,(keep g old a ha).trans bit⟩,
      fun p hp => uniq p ⟨hp.1,(keep g old p hp.1).symm.trans hp.2⟩⟩
  rintro p ⟨g,hg,hp⟩
  rcases (T.mem_next pos).mp hg with rfl | old
  · rw [T.install_zero A gate c single turn survive p hp]
    simp [c',hp]
  have ne : p ≠ r := fun eq => Finset.disjoint_left.mp (T.fresh_apart old) hr (eq ▸ hp)
  have off := T.untouched_away old hp
  rw [keep g old p hp,T.project_outside A A p off,survive g (T.mem_untouched.mp old).1 p hp off]
  simp [ne]

/-- The disagreements on ordinary wires are exactly the previous
ones outside the cycle. This includes fixed points and retired ports. -/
theorem install_ordinary (pos : 0 < k) (A : Assignment n m) (p : Port n m) :
    T.project A A p.1 p.2 ≠ T.project A A ((T.next pos).wire p).1 ((T.next pos).wire p).2 ↔
      T.away p ∧ A p.1 p.2 ≠ A (L.wire p).1 (L.wire p).2 := by
  by_cases off : T.away p
  · have eq : (T.next pos).wire p = L.wire p := ite_eq_left off
    rw [eq,T.project_outside A A p off,T.project_outside A A _ ((T.away_wire p).mpr off),
      and_iff_right off]
  have eq : (T.next pos).wire p = p := ite_eq_right off
  simp [eq,off]

end TriangleFree.Search.Layout.Round
