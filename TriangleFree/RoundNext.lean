-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Incidence

@[expose] public section

/-!
Installing the new center. Real sites each provide a new left mark.
At a center visit only old marks away from the trace are inherited.
The resulting sets are pairwise disjoint and the total balance
equation is exactly the sum of the contributions of the visits.
-/
namespace TriangleFree.Search.Layout.Round
open scoped Classical
noncomputable section

variable {P : Type*} [Fintype P] {L : Layout P} {k : ℕ} (T : L.Round k)

theorem group_apart (i j : Fin k) (ne : i ≠ j) : Disjoint (T.groupPart i) (T.groupPart j) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hi hj
  cases a : T.visit i with
  | none =>
    obtain ⟨r,_,hl,_⟩ := T.real i a
    rw [T.group_real hl, Finset.mem_singleton] at hi
    subst r
    cases b : T.visit j with
    | none =>
      obtain ⟨s,_,hl',_⟩ := T.real j b
      rw [T.group_real hl', Finset.mem_singleton] at hj
      subst s
      exact ne (T.C.left_inj (hl.trans hl'.symm))
    | some g =>
      rw [T.group_center b] at hj
      exact ((Finset.mem_filter.mp hj).2 i).1 hl.symm
  | some g =>
    rw [T.group_center a] at hi
    obtain ⟨hg,away⟩ := Finset.mem_filter.mp hi
    cases b : T.visit j with
    | none =>
      obtain ⟨s,_,hl,_⟩ := T.real j b
      rw [T.group_real hl, Finset.mem_singleton] at hj
      subst s
      exact (away j).1 hl.symm
    | some f =>
      rw [T.group_center b] at hj
      have diff : g ≠ f := fun e => ne (T.once i j f (a.trans (congrArg some e)) b)
      exact Finset.disjoint_left.mp (L.apart _ (T.center i g a).1 _ (T.center j f b).1 diff)
        hg (Finset.mem_filter.mp hj).1

theorem sum_amounts (y : P → ℤ) : ∑ i, T.amounts y i = ∑ p ∈ T.fresh, y p := by
  rw [fresh, Finset.sum_biUnion (fun i _ j _ => T.group_apart i j)]
  rfl

theorem fresh_apart {g : Finset P} (hg : g ∈ T.untouched) : Disjoint T.fresh g := by
  refine Finset.disjoint_left.mpr ?_
  intro p h hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  cases a : T.visit i with
  | none =>
    obtain ⟨r,_,hl,_⟩ := T.real i a
    rw [T.group_real hl, Finset.mem_singleton] at hi
    subst r
    exact (T.untouched_away hg hp i).1 hl.symm
  | some f =>
    rw [T.group_center a] at hi
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hg
    have ne : f ≠ g := fun e => miss i (a.trans (congrArg some e))
    exact Finset.disjoint_left.mp (L.apart _ (T.center i f a).1 _ mem ne)
      (Finset.mem_filter.mp hi).1 hp

theorem fresh_of_left {i : Fin k} {p : P} (h : T.C.left i = .inl p) : p ∈ T.fresh :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by rw [T.group_real h]; exact Finset.mem_singleton_self _⟩

theorem fresh_nonempty (pos : 0 < k) : T.fresh.Nonempty := by
  let i : Fin k := ⟨0,pos⟩
  cases a : T.visit i with
  | none =>
    obtain ⟨p,_,hl,_⟩ := T.real i a
    exact ⟨p,T.fresh_of_left hl⟩
  | some g =>
    obtain ⟨mem,_,_,q,hq,_,hr⟩ := T.center i g a
    have m : L.marked q := ⟨g,mem,hq⟩
    refine ⟨q,T.fresh_of_left (i := CycleOdd.next i) ?_⟩
    rw [← T.C.wire,hr]
    simp [mate,m]

theorem fresh_fixed {p : P} (h : p ∈ T.fresh) : T.wire p = p := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  cases a : T.visit i with
  | none =>
    obtain ⟨r,_,hl,_⟩ := T.real i a
    rw [T.group_real hl, Finset.mem_singleton] at hi
    subst r
    have no : ¬T.away p := fun h => (h i).1 hl.symm
    simp [wire,no]
  | some g =>
    rw [T.group_center a] at hi
    have eq := L.fixed _ (T.center i g a).1 p (Finset.mem_filter.mp hi).1
    simp [wire,eq]

omit [Fintype P] in
theorem wire_inv : Function.Involutive T.wire := by
  intro p
  by_cases h : T.away p <;> simp [wire,T.away_wire,h,L.inv p]

def next (pos : 0 < k) : Layout P where
  wire := T.wire
  inv := T.wire_inv
  groups := insert T.fresh T.untouched
  apart := by
    intro g hg f hf ne
    rcases Finset.mem_insert.mp hg with rfl | old
    · exact T.fresh_apart ((Finset.mem_insert.mp hf).resolve_left ne.symm)
    rcases Finset.mem_insert.mp hf with rfl | old'
    · exact (T.fresh_apart old).symm
    exact L.apart _ (Finset.mem_filter.mp old).1 _ (Finset.mem_filter.mp old').1 ne
  present := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | old
    · exact T.fresh_nonempty pos
    exact L.present _ (Finset.mem_filter.mp old).1
  fixed := by
    intro g hg p hp
    rcases Finset.mem_insert.mp hg with rfl | old
    · exact T.fresh_fixed hp
    simp [wire,L.fixed _ (Finset.mem_filter.mp old).1 p hp]

theorem balanced_next (pos : 0 < k) (y : P → ℤ) : (T.next pos).Balanced y ↔ T.After y := by
  simp only [Balanced,next,Finset.forall_mem_insert,After]
  rw [and_comm (a := (∑ p ∈ T.fresh, y p = 0))]

end
end TriangleFree.Search.Layout.Round
