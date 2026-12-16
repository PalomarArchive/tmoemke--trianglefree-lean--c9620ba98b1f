-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Frame

@[expose] public section

namespace TriangleFree.Search.Layout.Round
variable {P : Type*} {k : ℕ} {L : Layout P} (T : L.Round k)

theorem live_left {i p} (hl : T.C.left i = .inl p) : L.live p := by
  obtain ⟨j,rfl⟩ := CycleOdd.next_surjective k i
  intro fix
  apply T.C.separate (CycleOdd.next j) j
  rw [hl,← fix,← hl,← T.C.wire,L.mate_inv]

theorem live_right {i p} (hr : T.C.right i = .inl p) : L.live p := by
  intro fix
  apply T.C.separate (CycleOdd.next i) i
  rw [← T.C.wire,hr,fix]

theorem is_real {i p} (hl : T.C.left i = .inl p) : T.visit i = none := by
  cases h : T.visit i with
  | none => rfl
  | some g =>
    obtain ⟨_,_,_,_,_,h',_⟩ := T.center i g h
    simp [hl] at h'

end TriangleFree.Search.Layout.Round
