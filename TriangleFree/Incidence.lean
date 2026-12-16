-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Round

@[expose] public section

/-!
The trace meets either both ends of a wire or neither end. Thus every
mark of an untouched center is away from the real sites, while a mark
of an absorbed center survives precisely when its copy was not visited.
-/
namespace TriangleFree.Search.Layout.Round
open scoped Classical
noncomputable section

variable {P : Type*} {L : Layout P} {k : ℕ} (T : L.Round k)

theorem off_mate (z : P ⊕ P) : T.off (L.mate z) ↔ T.off z := by
  have step (x : P ⊕ P) (h : T.off x) : T.off (L.mate x) := by
    intro i
    constructor
    · obtain ⟨j,rfl⟩ := CycleOdd.next_surjective k i
      rw [← T.C.wire]
      exact L.mate_inv.injective.ne (h j).2
    · intro e
      apply (h (CycleOdd.next i)).1
      rw [← T.C.wire,← e,L.mate_inv x]
  exact ⟨fun h => by simpa only [L.mate_inv z] using step _ h, step z⟩

theorem away_wire (p : P) : T.away (L.wire p) ↔ T.away p := by
  by_cases h : L.marked p
  · rw [L.marked_fixed h]
  simpa only [away,mate,ite_eq_right h] using T.off_mate (.inl p)

theorem away_clone {p : P} (h : L.marked p) : T.away p ↔ T.off (.inr p) := by
  simpa only [away,mate,ite_eq_left h] using T.off_mate (.inr p)

theorem untouched_away {g : Finset P} (hg : g ∈ T.untouched) {p : P} (hp : p ∈ g) :
    T.away p := by
  obtain ⟨mem,notIn⟩ := Finset.mem_filter.mp hg
  rw [T.away_clone ⟨g,mem,hp⟩]
  intro i
  cases h : T.visit i with
  | none =>
    obtain ⟨r,s,hl,hr⟩ := T.real i h
    simp [hl,hr]
  | some a =>
    obtain ⟨ha,r,rIn,s,sIn,hl,hr⟩ := T.center i a h
    have ne : g ≠ a := fun e => notIn i (by rw [e,h])
    have dj := Finset.disjoint_left.mp (L.apart g mem a ha ne) hp
    rw [hl,hr]
    exact ⟨fun e => dj (Sum.inr.inj e ▸ rIn),fun e => dj (Sum.inr.inj e ▸ sIn)⟩

variable [Fintype P]

theorem group_real {i : Fin k} {p : P} (hl : T.C.left i = .inl p) :
    T.groupPart i = {p} := by
  cases h : T.visit i with
  | none =>
    ext q
    simp [groupPart,h,hl,eq_comm]
  | some a =>
    obtain ⟨_,r,_,_,_,hr,_⟩ := T.center i a h
    simp [hr] at hl

theorem group_center {i : Fin k} {g : Finset P} (h : T.visit i = some g) :
    T.groupPart i = g.filter T.away := by
  simp [groupPart,h]

end
end TriangleFree.Search.Layout.Round
