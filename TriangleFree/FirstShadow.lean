-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Roots
public import TriangleFree.FirstPrice
public import TriangleFree.TurnsStep

@[expose] public section

/-! A feasible original assignment projects to a witness for bounding
the first price motion. A parity row ensures that at least one mark at
the new center is selected. -/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) {Z : Assignment n m}

theorem projected_mark (agree : Agrees W Z) :
    ∃ i, B.C.firstProject B.word B.same Z (B.C.left i).1 (B.C.left i).2 = true := by
  obtain ⟨t, ht, ht1⟩ := row_has_one B.valid agree
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  change readTest Z (B.C.newMark B.word i) = 1 at ht1
  rw [B.C.first_read_project B.word B.same] at ht1
  refine ⟨i, ?_⟩
  split at ht1
  · assumption
  · exact (zero_ne_one ht1).elim

theorem shadow (s : Sweep ℝ n m 1) (wires : s.wires = W)
    (left : ∀ i, s.slot (B.C.left i) = some 0)
    (zero : ∀ i, s.ordinary (B.C.left i) = 0 ∧ s.ordinary (B.C.right i) = 0)
    (feas : Feasible W S Z) :
    s.Shadow B.dom (B.C.firstProject B.word B.same Z) := by
  refine ⟨fun v => Finset.mem_image_of_mem _ (feas.1 v), ?_, ?_⟩
  · intro p
    by_cases h : s.ordinary p = 0
    · exact Or.inl h
    have off : B.outside p := fun i =>
      ⟨fun e => h (e.symm ▸ (zero i).1), fun e => h (e.symm ▸ (zero i).2)⟩
    right
    rw [wires, B.C.first_project_outside B.word B.same Z p off,
      B.C.first_project_outside B.word B.same Z _ (B.outside_mate off)]
    exact feas.2 p
  · intro c
    obtain ⟨i, hi⟩ := B.projected_mark feas.2
    rw [Subsingleton.elim c 0, Sweep.count]
    refine le_trans ?_ (Finset.single_le_sum (fun p _ => ?_) (Finset.mem_univ (B.C.left i)))
    · simp [left i, hi, asScalar]
    · unfold asScalar
      split_ifs <;> norm_num

end TriangleFree.Search.FirstCycle
