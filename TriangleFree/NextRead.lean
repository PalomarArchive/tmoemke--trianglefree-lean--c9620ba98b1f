-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NextZero
public import TriangleFree.NextProjection

@[expose] public section

/-!
Each test of the second row has a fixed representative coordinate in
the twice projected assignment. This correspondence holds for every
input, independently of the scores and the chosen lift.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)
    (U : Assignment n m) (i : Fin B.k) {a : Port n m ⊕ Fin B.k}
    (c : ClosedCycle B.centerMate (B.edges H U i) (B.bits U i) a)

/-- No site of the new trace consumes an inherited mark. -/
theorem surviving_coordinate {j : Fin c.k} (center : ¬ (c.C.left j).isLeft = true)
    {r : Fin B.k} (mem : B.C.newMark B.word r ∈ B.nextOut H U i c j) (l : Fin c.k) :
    Sum.inl (B.C.left r) ≠ c.C.left l ∧ Sum.inl (B.C.left r) ≠ c.C.right l := by
  by_cases real : (c.C.left l).isLeft = true
  · have ne := (B.next_live H U i c j center _ mem).2 l real
    constructor
    · exact fun eq => ne.1 ((B.label_mark r).symm.trans (congrArg B.label eq))
    · exact fun eq => ne.2 ((B.label_mark r).symm.trans (congrArg B.label eq))
  obtain ⟨x,y,hx,hy,_⟩ := B.center_visit H U i c l real
  simp [hx,hy]

/-- At a real visit the representative is the left coordinate. A test
inherited from the center keeps its former representative. -/
theorem next_read (t : Test n m) (ht : t ∈ Finset.univ.biUnion (B.nextOut H U i c)) :
    ∃ b : Fin m, ∀ Y : Assignment n m, readTest Y t =
      if B.nextProject H U i c (B.C.firstProject B.word B.same Y) t.1 b then 1 else 0 := by
  obtain ⟨j,_,mem⟩ := Finset.mem_biUnion.mp ht
  by_cases real : (c.C.left j).isLeft = true
  · rw [nextOut,ite_eq_left real,Finset.mem_singleton] at mem
    obtain ⟨ml,mr,ne,gate⟩ := B.next_site H U i c j real
    have hist := (B.C.first_history B.word B.same B.single).valid.2
    have dj := hist.separate _ ml _ mr ne gate
    obtain ⟨p,q,hp,hq,_⟩ := B.real_visit H U i c j real
    have free := B.visit_nonfixed H U i c j
    have vertex : t.1 = p.1 := by
      rw [mem,hp]
      exact B.label_gate p
    refine ⟨p.2,?_⟩
    intro Y
    rw [vertex,mem,join_read gate dj]
    rw [hp,hq] at free ⊢
    rw [B.label_read Y p free.1,B.label_read Y q free.2,
      (B.next_project_pair H U i c _ j hp hq).1]
    exact (by decide : ∀ x y u v : Bool,
      ((if x then (1 : ZMod 2) else 0) + (if y then 1 else 0)) +
      ((if u then 1 else 0) + (if v then 1 else 0)) =
      if xor (xor u v) (xor x y) then 1 else 0) _ _ _ _
  have orig : t ∈ B.C.markSet B.word := by
    rw [nextOut,ite_eq_right real] at mem
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp mem).2).2
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp orig
  have off := B.surviving_coordinate H U i c real mem
  refine ⟨(B.C.left r).2,?_⟩
  intro Y
  rw [B.C.first_read_project B.word B.same Y,
    show (B.C.newMark B.word r).1 = (B.C.left r).1 from rfl,
    B.next_project_outside H U i c _ _ off]

end TriangleFree.Search.FirstCycle
