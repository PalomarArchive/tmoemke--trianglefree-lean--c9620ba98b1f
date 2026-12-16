-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTopHistory

@[expose] public section

/-!
The reverse operation leaves every outstanding fault on its original
two occurrences, with the same bits at both ends. This includes an
outstanding root at another center.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U : Position W D K} {a : Port n m ⊕ Port n m}
    {T : X.L.Round k} {r p : Port n m}

def markFault (X : Position W D K) (p : Port n m) :=
  X.L.marked p ∧ X.A p.1 p.2 ≠ X.c p

structure SameFaults (V U : Position W D K) : Prop where
  plain : ∀ p, p ∈ U.defects ↔ p ∈ V.defects
  marks : ∀ p, U.markFault p ↔ V.markFault p
  ordinary : ∀ p, p ∈ V.defects → U.L.wire p = V.L.wire p ∧ U.A p.1 p.2 = V.A p.1 p.2
  marked : ∀ p, V.markFault p → U.c p = V.c p ∧ U.A p.1 p.2 = V.A p.1 p.2

theorem bad_real (X : Position W D K) (p : Port n m) :
    X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)) ↔ p ∈ X.defects ∨ X.markFault p := by
  by_cases h : X.L.marked p
  · rw [X.real_mate h,mem_defects,X.L.marked_fixed h]
    simp only [markFault,h,ne_eq,not_true_eq_false,false_or,true_and]
    rfl
  rw [Layout.mate,ite_eq_right h,mem_defects]
  simp only [markFault,h,false_and,or_false]
  rfl

theorem bad_copy (X : Position W D K) (p : Port n m) :
    X.bits (.inr p) ≠ X.bits (X.L.mate (.inr p)) ↔ X.markFault p := by
  by_cases h : X.L.marked p
  · rw [X.copy_mate h,ne_comm]
    exact (and_iff_right h).symm
  rw [Layout.mate,ite_eq_right h]
  simp [markFault,h]

namespace SameFaults
variable (same : V.SameFaults U)
include same

theorem bad (z) :
    U.bits z ≠ U.bits (U.L.mate z) ↔ V.bits z ≠ V.bits (V.L.mate z) := by
  cases z with
  | inl p => rw [bad_real,bad_real,same.plain,same.marks]
  | inr p => rw [bad_copy,bad_copy,same.marks]

theorem fixed (z) (h : V.bits z ≠ V.bits (V.L.mate z)) :
    U.L.mate z = V.L.mate z ∧ U.bits z = V.bits z := by
  cases z with
  | inl p =>
    rcases (V.bad_real p).mp h with old | mark
    · have off : ¬V.L.marked p := fun hp => mem_defects.mp old (by rw [V.L.marked_fixed hp])
      have no : ¬U.L.marked p := fun hp =>
        mem_defects.mp ((same.plain p).mpr old) (by rw [U.L.marked_fixed hp])
      obtain ⟨eq,bits⟩ := same.ordinary p old
      exact ⟨by simp [Layout.mate,no,off,eq],bits⟩
    exact ⟨(U.real_mate ((same.marks p).mpr mark).1).trans (V.real_mate mark.1).symm,
      (same.marked p mark).2⟩
  | inr p =>
    have mark := (V.bad_copy p).mp h
    exact ⟨(U.copy_mate ((same.marks p).mpr mark).1).trans (V.copy_mate mark.1).symm,
      (same.marked p mark).1⟩

theorem targets (bad : V.bits a ≠ V.bits (V.L.mate a)) :
    V.SameTargets a bad U a ((same.bad a).mpr bad) := by
  refine ⟨fun z => ?_,fun z hz => (same.fixed z hz.1).2,fun z hz => (same.fixed z hz.1).1⟩
  change (U.bits z ≠ U.bits (U.L.mate z) ∧ ¬(z = a ∨ z = U.L.mate a)) ↔
    (V.bits z ≠ V.bits (V.L.mate z) ∧ ¬(z = a ∨ z = V.L.mate a))
  rw [same.bad,(same.fixed a bad).1]

end SameFaults

theorem Step.same_faults (step : X.Step T Y r) (suffix : Y.Suffix V)
    (layout : U.L = X.L) (agree : ∀ p ∈ T.fresh, V.A p.1 p.2 = V.c p)
    (reopen : Reopened (X := X) T Y V.A V.c U.A U.c) : V.SameFaults U := by
  have keep (g) (hg : g ∈ T.untouched) (p) (hp : p ∈ g) :
      U.c p = V.c p ∧ U.A p.1 p.2 = V.A p.1 p.2 :=
    ⟨reopen.kept g hg p hp,reopen.exterior p (T.untouched_away hg hp)⟩
  have survives (p) (hp : V.markFault p) : ∃ g ∈ T.untouched, p ∈ g := by
    obtain ⟨⟨g,hg,hp⟩,bad⟩ := hp
    rw [suffix.layout,step.layout] at hg
    exact ⟨_,((T.mem_next step.pos).mp hg).resolve_left (fun e => bad (agree p (e ▸ hp))),hp⟩
  refine ⟨fun p => ?_,fun p => ?_,fun p h => ?_,fun p hp => ?_⟩
  · rw [mem_defects,mem_defects,layout,suffix.layout]
    exact reopen.ordinary p
  · constructor
    · rintro ⟨⟨g,hg,mem⟩,ne⟩
      rw [layout] at hg
      have live : g ∈ T.untouched := by_contra fun no => ne (reopen.restored g hg no p mem)
      obtain ⟨hc,ha⟩ := keep _ live p mem
      exact ⟨⟨_,by rw [suffix.layout]; exact step.untouched_group live,mem⟩,by rwa [← hc,← ha]⟩
    intro hp
    obtain ⟨g,hg,mem⟩ := survives p hp
    obtain ⟨hc,ha⟩ := keep _ hg p mem
    exact ⟨⟨_,by rw [layout]; exact (T.mem_untouched.mp hg).1,mem⟩,by rw [ha,hc]; exact hp.2⟩
  · have away : T.away p := by
      by_contra no
      exact mem_defects.mp h (by rw [suffix.layout,step.layout,
        show (T.next step.pos).wire p = p from ite_eq_right no])
    exact ⟨by rw [layout,suffix.layout,step.layout]; exact (ite_eq_left away).symm,
      reopen.exterior p away⟩
  obtain ⟨g,hg,mem⟩ := survives p hp
  exact keep _ hg p mem

end TriangleFree.Search.Position
