-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Center

@[expose] public section

/-! Labels for the next contraction. The two ports of a center wire
read the same fresh mark. An exterior real argument still reads its
original singleton. Retired arguments are fixed points of the
involution and are never required to be on the frontier. -/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual TriangleFree.CycleOdd.Trace

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
  {W : Wires n m} (B : FirstCycle W S G D)

noncomputable def label : Port n m ⊕ Fin B.k → Test n m := by
  classical
  exact Sum.elim (fun p =>
    if h : ∃ i, B.C.left i = p then B.C.newMark B.word h.choose else primitive p)
    (B.C.newMark B.word)

theorem label_mark (i : Fin B.k) :
    B.label (.inl (B.C.left i)) = B.C.newMark B.word i := by
  have h : ∃ j, B.C.left j = B.C.left i := ⟨i,rfl⟩
  simp only [label, Sum.elim_inl, dite_eq_left h, B.C.left_inj h.choose_spec]

theorem label_center (i : Fin B.k) :
    B.label (.inr i) = B.C.newMark B.word i := rfl

theorem label_singleton {p : Port n m} (off : ¬ ∃ i, B.C.left i = p) :
    B.label (.inl p) = primitive p := by
  simp only [label, Sum.elim_inl, dite_eq_right off]

theorem label_outside {p : Port n m} (off : B.outside p) :
    B.label (.inl p) = primitive p :=
  B.label_singleton fun ⟨i,e⟩ => (off i).1 e.symm

theorem label_gate (p : Port n m) : (B.label (.inl p)).1 = p.1 := by
  by_cases mark : ∃ i, B.C.left i = p
  · obtain ⟨i,rfl⟩ := mark
    rw [B.label_mark]
    rfl
  rw [B.label_singleton mark]
  rfl

theorem label_wires (Y : Assignment n m) (agree : Agrees W Y) (z : Port n m ⊕ Fin B.k) :
    readTest Y (B.label z) = readTest Y (B.label (B.centerMate z)) := by
  cases z with
  | inr i =>
    change readTest Y (B.label (.inr i)) = readTest Y (B.label (.inl (B.C.left i)))
    rw [B.label_mark, B.label_center]
  | inl p =>
    by_cases off : B.outside p
    · rw [B.centerMate_outside off,B.label_outside off,B.label_outside (B.outside_mate off)]
      simp only [read_primitive,reading,agree p]
    have used := not_not.mp (mt (B.outside_iff_unused _).mpr off)
    rcases used with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [B.centerMate_mark,B.label_mark,B.label_center]
    rw [B.centerMate_retired]

theorem label_size (t : Test n m) (h : t ∈ B.C.visible B.word) : t.2.1.Nonempty := by
  rcases Finset.mem_union.mp h with mark | old
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mark
    exact ⟨(B.C.left i).2,by simp [newMark,joinTest,primitive]⟩
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp old
  exact ⟨p.2,Finset.mem_singleton_self _⟩

theorem label_inj : Function.Injective (fun p => B.label (.inl p)) := by
  intro p q eq
  change B.label (.inl p) = B.label (.inl q) at eq
  by_cases hp : ∃ i, B.C.left i = p
  · obtain ⟨i,rfl⟩ := hp
    rw [B.label_mark] at eq
    by_cases hq : ∃ j, B.C.left j = q
    · obtain ⟨j,rfl⟩ := hq
      rw [B.label_mark] at eq
      exact congrArg B.C.left (B.C.mark_injective B.word B.same eq)
    rw [B.label_singleton hq] at eq
    exact (B.C.mark_ne_primitive B.word B.same i q eq).elim
  rw [B.label_singleton hp] at eq
  by_cases hq : ∃ j, B.C.left j = q
  · obtain ⟨j,rfl⟩ := hq
    rw [B.label_mark] at eq
    exact (B.C.mark_ne_primitive B.word B.same j p eq.symm).elim
  rw [B.label_singleton hq] at eq
  exact primitive_injective eq

theorem label_mem {p : Port n m} (ne : B.centerMate (.inl p) ≠ .inl p) :
    B.label (.inl p) ∈ B.C.visible B.word := by
  by_cases off : B.outside p
  · rw [B.label_outside off]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,off⟩))
  have used := not_not.mp (mt (B.outside_iff_unused _).mpr off)
  rcases used with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [B.label_mark]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact (ne (B.centerMate_retired i)).elim

/-- Reading a real label in the original assignment gives exactly the
projected bit at that port, provided the port has a wire. -/
theorem label_read (Y : Assignment n m) (p : Port n m)
    (ne : B.centerMate (.inl p) ≠ .inl p) :
    readTest Y (B.label (.inl p)) =
      if B.C.firstProject B.word B.same Y p.1 p.2 then 1 else 0 := by
  by_cases off : B.outside p
  · rw [B.label_outside off, read_primitive, B.C.first_project_outside _ _ _ _ off]
    rfl
  have used := not_not.mp (mt (B.outside_iff_unused _).mpr off)
  rcases used with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [B.label_mark, B.C.first_project_mark]
    change result (B.C.newMark B.word i) (Y (B.C.left i).1) = _
    rw [B.C.mark_result B.word B.same i,B.same i]
    have eq : ∀ a b x y : Bool, xor (xor a x) (xor b y) = xor (xor a b) (xor x y) :=
      by decide
    simp only [eq (B.word (B.C.right i).1 (B.C.left i).2)
      (B.word (B.C.right i).1 (B.C.right i).2)
      (Y (B.C.right i).1 (B.C.left i).2) (Y (B.C.right i).1 (B.C.right i).2)]
  exact (ne (B.centerMate_retired i)).elim

end TriangleFree.Search.FirstCycle
