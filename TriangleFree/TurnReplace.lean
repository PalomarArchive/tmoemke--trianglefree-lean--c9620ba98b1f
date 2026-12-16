-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase

@[expose] public section

/-! Extend a cover across a deleted subfamily by using only free
incidences. Turns outside the target family are discarded. -/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {P : Paint α} {F : Family α}

theorem Bad.replace (bad : Bad P F) (keep : Finset α → Prop)
    (miss : ∃ A ∈ F, ¬keep A) (p : Plan α) (pairs : ∀ x, Signs.Prescription (p x))
    (good : ∀ x y z, p x y z → P x y ≠ P x z)
    (free : ∀ x y z, p x y z → ∀ A ∈ F, keep A → x ∈ A → y ∉ A)
    (done : ∀ A ∈ F, ¬keep A → Hits p A) : False := by
  have sub : F.filter keep ⊂ F := by
    obtain ⟨A,hA,h⟩ := miss
    exact ⟨filter_subset _ _,fun h' => h (mem_filter.mp (h' hA)).2⟩
  obtain ⟨r,h,hit⟩ := bad.less _ sub
  have apart (x y z w : α) (hp : p x y z) (hr : r x y w) : False := by
    obtain ⟨inF,k⟩ := mem_filter.mp (h.good x y w hr).1
    exact free x y z hp _ inF k (by simp) (by simp)
  let t : Plan α := fun x y z => r x y z ∨ (p x y z ∧ {x,y,z} ∈ F)
  apply bad.fail
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · intro x
    constructor
    · rintro y z (hr | ⟨hp,m⟩)
      · exact .inl ((h.pairs x).swap hr)
      · exact .inr ⟨(pairs x).swap hp,by rw [pair_comm z y]; exact m⟩
    · rintro y z (hr | ⟨hp,_⟩)
      · exact (h.pairs x).free hr
      · exact (pairs x).free hp
    · rintro y z w (hr | ⟨hp,_⟩) (hs | ⟨hq,_⟩)
      · exact (h.pairs x).unique hr hs
      · exact (apart x y w z hq hr).elim
      · exact (apart x y z w hp hs).elim
      · exact (pairs x).unique hp hq
  · rintro x y z (hr | ⟨hp,m⟩)
    · exact ⟨sub.1 (h.good _ _ _ hr).1,(h.good _ _ _ hr).2⟩
    · exact ⟨m,good _ _ _ hp⟩
  · intro A hA
    by_cases k : keep A
    · obtain ⟨x,y,z,eq,hr⟩ := hit A (mem_filter.mpr ⟨hA,k⟩)
      exact ⟨x,y,z,eq,.inl hr⟩
    · obtain ⟨x,y,z,eq,hp⟩ := done A hA k
      exact ⟨x,y,z,eq,.inr ⟨hp,eq ▸ hA⟩⟩

end TriangleFree.Turn
