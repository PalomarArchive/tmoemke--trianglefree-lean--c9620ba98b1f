-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NextRow

@[expose] public section

/-!
The next row vanishes at every lift of the projected reference. At real
visits the two input readings cancel the reference parity. At a center
visit all surviving marks are zero since their wires are off the trace
and every other possible disagreement is exterior.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)
    (U : Assignment n m) (i : Fin B.k) {a : Port n m ⊕ Fin B.k}
    (c : ClosedCycle B.centerMate (B.edges H U i) (B.bits U i) a)

private theorem next_center_path (j : Fin B.k) :
    Relation.EqvGen (B.edges H U i) (.inr i) (.inr j) := by
  by_cases eq : j = i
  · rw [eq]
    exact .refl _
  exact .rel _ _ (Or.inl ⟨rfl,eq⟩)

/-- The only center ports on the trace are the two at its center visit.
The selected singleton belongs to this pair. -/
theorem next_inherited_zero
    (others : ∀ z, B.bits U i z ≠ B.bits U i (B.centerMate z) →
      z ≠ a → z ≠ B.centerMate a → ∃ p, z = .inl p ∧ B.outside p ∧ p ∈ D)
    {j : Fin c.k} {r s : Fin B.k}
    (left : c.C.left j = .inr r) (right : c.C.right j = .inr s)
    (pick : (r = i ∧ s ≠ i) ∨ (s = i ∧ r ≠ i)) (u : Fin B.k) (ur : u ≠ r) (us : u ≠ s) :
    U (B.C.left u).1 (B.C.left u).2 = false := by
  have ne : u ≠ i := by
    rcases pick with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ur
    · exact us
  have path : Relation.EqvGen (B.edges H U i) (c.C.left j) (.inr u) := by
    rw [left]
    exact .trans _ _ _ (.symm _ _ (B.next_center_path H U i r)) (B.next_center_path H U i u)
  have noLeft (h : Fin c.k) : Sum.inr u ≠ c.C.left h := by
    intro eq
    have same := c.distinct j h (eq ▸ path)
    subst h
    exact ur (Sum.inr.inj (eq.trans left))
  have noRight (h : Fin c.k) : Sum.inr u ≠ c.C.right h := by
    intro eq
    have via : Relation.EqvGen (B.edges H U i) (c.C.left j) (c.C.right h) := eq ▸ path
    have same := c.distinct j h (.trans _ _ _ via (.symm _ _ (.rel _ _ (c.turns h))))
    subst h
    exact us (Sum.inr.inj (eq.trans right))
  have first : Sum.inr u ≠ a := by rw [← c.first]; exact noLeft _
  have last : Sum.inr u ≠ B.centerMate a := by
    obtain ⟨b,hb⟩ := CycleOdd.next_surjective c.k ⟨0,c.positive⟩
    rw [← c.first, ← hb, ← c.C.wire, B.centerMate_inv]
    exact noRight _
  have agree : B.bits U i (.inr u) = B.bits U i (B.centerMate (.inr u)) := by
    by_contra err
    obtain ⟨_,impossible,_⟩ := others _ err first last
    cases impossible
  change decide (u = i) = U (B.C.left u).1 (B.C.left u).2 at agree
  exact agree.symm.trans (decide_eq_false ne)

/-- Every test of the next row is zero on every lift of the projected
assignment. The lift need not agree on the wires. -/
theorem next_zero
    (others : ∀ z, B.bits U i z ≠ B.bits U i (B.centerMate z) →
      z ≠ a → z ≠ B.centerMate a → ∃ p, z = .inl p ∧ B.outside p ∧ p ∈ D)
    (Y : Assignment n m) (proj : B.C.firstProject B.word B.same Y = U)
    (t : Test n m) (ht : t ∈ Finset.univ.biUnion (B.nextOut H U i c)) :
    readTest Y t = 0 := by
  obtain ⟨j,_,mem⟩ := Finset.mem_biUnion.mp ht
  by_cases real : (c.C.left j).isLeft = true
  · rw [nextOut,ite_eq_left real,Finset.mem_singleton] at mem
    obtain ⟨ml,mr,ne,gate⟩ := B.next_site H U i c j real
    have hist := (B.C.first_history B.word B.same B.single).valid.2
    have dj := hist.separate _ ml _ mr ne gate
    rw [mem, join_read gate dj]
    obtain ⟨p,q,hp,hq,_⟩ := B.real_visit H U i c j real
    have free := B.visit_nonfixed H U i c j
    rw [hp,hq] at free ⊢
    rw [B.label_read Y p free.1,B.label_read Y q free.2,proj]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _
  rw [nextOut,ite_eq_right real] at mem
  obtain ⟨r,s,hr,hs,pick⟩ := B.center_visit H U i c j real
  rw [hr,hs,B.label_center,B.label_center] at mem
  obtain ⟨ns,mem⟩ := Finset.mem_erase.mp mem
  obtain ⟨nr,mem⟩ := Finset.mem_erase.mp mem
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp mem
  have ur : u ≠ r := fun e => nr (congrArg (B.C.newMark B.word) e)
  have us : u ≠ s := fun e => ns (congrArg (B.C.newMark B.word) e)
  have zero := B.next_inherited_zero H U i c others hr hs pick u ur us
  rw [B.C.first_read_project B.word B.same Y,proj,zero]
  rfl

end TriangleFree.Search.FirstCycle
