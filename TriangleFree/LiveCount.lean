-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FrameLabels
public import TriangleFree.LivePorts
public import TriangleFree.UpdateFrame

@[expose] public section

/-!
Only the real right endpoints leave the set of live ports. Visiting
a center can transfer marks to a new owner but cannot erase any
additional argument. The rank therefore drops by the number of real
visits, irrespective of how many visits occur at a given gate.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual
open scoped Classical
noncomputable section

variable {n m k : ℕ}

def count (L : Layout (Port n m)) : ℕ := (Finset.univ.filter L.live).card

theorem count_le (L : Layout (Port n m)) : L.count ≤ n*m := by
  simpa [count,Port] using Finset.card_le_card (Finset.filter_subset L.live Finset.univ)

namespace Round

variable {L : Layout (Port n m)} (T : L.Round k) (pos : 0 < k)

theorem keep_live {p : Port n m} (hp : L.live p) (avoid : ∀ i, T.C.right i ≠ .inl p) :
    (T.next pos).live p := by
  have fresh : p ∈ T.fresh → (T.next pos).live p :=
    (T.next pos).live_mark ((T.mem_next pos).mpr (.inl rfl))
  by_cases left : ∃ i, T.C.left i = .inl p
  · obtain ⟨i,hi⟩ := left
    exact fresh (T.fresh_of_left hi)
  have away : T.away p := fun i =>
    ⟨fun h => left ⟨i,h.symm⟩,(avoid i).symm⟩
  rcases (L.live_iff p).mp hp with ⟨g,hg,mem⟩ | ne
  · by_cases visited : ∃ i, T.visit i = some g
    · obtain ⟨i,hi⟩ := visited
      apply fresh
      refine T.mem_fresh.mpr ⟨i,?_⟩
      rw [T.group_center hi]
      exact Finset.mem_filter.mpr ⟨mem,away⟩
    exact (T.next pos).live_mark ((T.mem_next pos).mpr (.inr
      (T.mem_untouched.mpr ⟨hg,not_exists.mp visited⟩))) mem
  have eq : (T.next pos).wire p = L.wire p := ite_eq_left away
  exact ((T.next pos).live_iff p).mpr (.inr fun e => ne (eq.symm.trans e))

theorem live_next (p : Port n m) : (T.next pos).live p ↔
    L.live p ∧ ∀ i, T.C.right i ≠ .inl p := by
  refine ⟨fun h => ?_,fun h => T.keep_live pos h.1 h.2⟩
  rcases T.live_cases pos p h with ⟨off,old⟩ | ⟨i,left⟩
  · exact ⟨old,fun j => (off j).2.symm⟩
  exact ⟨T.live_left left,fun j h => T.C.separate i j (left.trans h.symm)⟩

/-- Count real sites, with no bound on repetitions at one gate. -/
theorem count_drop : (T.next pos).count +
    (Finset.univ.filter fun i => T.visit i = none).card = L.count := by
  let real := Finset.univ.filter fun i => T.visit i = none
  let loc : Port n m → Port n m ⊕ Port n m := Sum.inl
  let old := Finset.univ.filter L.live
  let now := Finset.univ.filter (T.next pos).live
  have inj : Function.Injective loc := fun _ _ h => Sum.inl.inj h
  have eq : old.image loc = now.image loc ∪ real.image T.C.right := by
    ext z
    rw [Finset.mem_union]
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      by_cases last : ∃ i, T.C.right i = .inl p
      · obtain ⟨i,hi⟩ := last
        have real' : T.visit i = none := by
          cases h : T.visit i with
          | none => rfl
          | some g =>
            obtain ⟨_,_,_,_,_,_,hr⟩ := T.center i g h
            simp [hi] at hr
        exact .inr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,real'⟩,hi⟩)
      exact .inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        T.keep_live pos (Finset.mem_filter.mp hp).2 (not_exists.mp last)⟩))
    rintro (inNow | inReal)
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp inNow
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((T.live_next pos p).mp (Finset.mem_filter.mp hp).2).1⟩)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp inReal
    obtain ⟨_,p,_,hr⟩ := T.real i (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.live_right hr⟩,hr.symm⟩
  have dj : Disjoint (now.image loc) (real.image T.C.right) := by
    refine Finset.disjoint_left.mpr ?_
    intro z tz iz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp tz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp iz
    exact ((T.live_next pos p).mp (Finset.mem_filter.mp hp).2).2 i hi
  have card := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ inj,
    Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ T.C.right_inj] at card
  exact card.symm

theorem count_lt : (T.next pos).count < L.count := by
  obtain ⟨i,hi⟩ := T.real_exists pos
  have positive : 0 < (Finset.univ.filter fun j => T.visit j = none).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have := T.count_drop pos
  omega

end Round
end
end TriangleFree.Search.Layout
