-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Recipe
public import TriangleFree.Label
public import TriangleFree.SecondCycle

@[expose] public section

/-!
The next contraction on the augmented graph. Every turn at the center
uses the selected port, so there is at most one center visit. Its two
marks disappear. No surviving mark can be used by a real site, because
the other end of its wire would then be a visited center port.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)
    (U : Assignment n m) (i : Fin B.k) {a : Port n m ⊕ Fin B.k}
    (c : ClosedCycle B.centerMate (B.edges H U i) (B.bits U i) a)

noncomputable def nextOut (j : Fin c.k) : Row n m :=
  if (c.C.left j).isLeft then
    {joinTest (B.label (c.C.left j)) (B.label (c.C.right j))
      ((if B.bits U i (c.C.left j) then 1 else 0) +
       (if B.bits U i (c.C.right j) then 1 else 0))}
  else ((B.C.markSet B.word).erase (B.label (c.C.left j))).erase (B.label (c.C.right j))

theorem real_visit (j : Fin c.k) (real : (c.C.left j).isLeft = true) :
    ∃ p q : Port n m, c.C.left j = .inl p ∧ c.C.right j = .inl q ∧ Link B.dom H U p q := by
  have turn := c.turns j
  cases h : c.C.left j with
  | inr r => simp [h] at real
  | inl p =>
    rw [h] at turn
    cases g : c.C.right j with
    | inr s => rw [g] at turn; exact False.elim turn
    | inl q => exact ⟨p,q,rfl,rfl,by rw [g] at turn; exact turn⟩

theorem center_visit (j : Fin c.k) (center : ¬ (c.C.left j).isLeft = true) :
    ∃ r s : Fin B.k, c.C.left j = .inr r ∧ c.C.right j = .inr s ∧
      ((r = i ∧ s ≠ i) ∨ (s = i ∧ r ≠ i)) := by
  have turn := c.turns j
  cases h : c.C.left j with
  | inl p => simp [h] at center
  | inr r =>
    rw [h] at turn
    cases g : c.C.right j with
    | inl q => rw [g] at turn; exact False.elim turn
    | inr s => exact ⟨r,s,rfl,rfl,by rw [g] at turn; exact turn⟩

theorem visit_nonfixed (j : Fin c.k) :
    B.centerMate (c.C.left j) ≠ c.C.left j ∧ B.centerMate (c.C.right j) ≠ c.C.right j := by
  constructor
  · obtain ⟨t,rfl⟩ := CycleOdd.next_surjective c.k j
    rw [← c.C.wire, B.centerMate_inv]
    exact (c.C.separate _ t).symm.trans_eq (c.C.wire t).symm
  rw [c.C.wire]
  exact c.C.separate _ _

theorem next_site (j : Fin c.k) (real : (c.C.left j).isLeft = true) :
    B.label (c.C.left j) ∈ B.C.visible B.word ∧ B.label (c.C.right j) ∈ B.C.visible B.word ∧
    B.label (c.C.left j) ≠ B.label (c.C.right j) ∧
    (B.label (c.C.left j)).1 = (B.label (c.C.right j)).1 := by
  obtain ⟨p,q,hp,hq,link⟩ := B.real_visit H U i c j real
  have ne := B.visit_nonfixed H U i c j
  rw [hp,hq] at ne ⊢
  exact ⟨B.label_mem ne.1,B.label_mem ne.2,B.label_inj.ne link.ne,
    (B.label_gate p).trans (link.1.trans (B.label_gate q).symm)⟩

private theorem center_selected (j : Fin c.k) (center : ¬ (c.C.left j).isLeft = true) :
    c.C.left j = .inr i ∨ c.C.right j = .inr i := by
  obtain ⟨r,s,hr,hs,eq⟩ := B.center_visit H U i c j center
  rcases eq with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact .inl hr
  · exact .inr hs

theorem center_unique {j t : Fin c.k} (hj : ¬ (c.C.left j).isLeft = true)
    (ht : ¬ (c.C.left t).isLeft = true) : j = t := by
  rcases B.center_selected H U i c j hj with l | r <;>
    rcases B.center_selected H U i c t ht with p | q
  · exact c.C.left_inj (l.trans p.symm)
  · exact (c.C.separate j t (l.trans q.symm)).elim
  · exact (c.C.separate t j (p.trans r.symm)).elim
  · exact c.C.right_inj (r.trans q.symm)

private theorem mate_visited {p : Port n m ⊕ Fin B.k} {j : Fin c.k}
    (hp : c.C.left j = p ∨ c.C.right j = p) :
    ∃ t, c.C.left t = B.centerMate p ∨ c.C.right t = B.centerMate p := by
  rcases hp with rfl | rfl
  · obtain ⟨t,rfl⟩ := CycleOdd.next_surjective c.k j
    exact ⟨t,.inr (by rw [← c.C.wire, B.centerMate_inv])⟩
  exact ⟨_,.inl (c.C.wire j).symm⟩

private theorem inherited_avoid {j : Fin c.k} (center : ¬ (c.C.left j).isLeft = true)
    {r : Fin B.k} (first : B.C.newMark B.word r ≠ B.label (c.C.left j))
    (second : B.C.newMark B.word r ≠ B.label (c.C.right j))
    {p : Port n m} {t : Fin c.k} (hp : c.C.left t = .inl p ∨ c.C.right t = .inl p) :
    B.C.newMark B.word r ≠ B.label (.inl p) := by
  intro eq
  have ep : B.C.left r = p := B.label_inj ((B.label_mark r).trans eq)
  obtain ⟨s,hs⟩ := B.mate_visited H U i c hp
  rw [← ep, B.centerMate_mark] at hs
  have atCenter : ¬ (c.C.left s).isLeft = true := by
    intro real
    obtain ⟨x,y,hx,hy,_⟩ := B.real_visit H U i c s real
    simp [hx,hy] at hs
  have same := B.center_unique H U i c center atCenter
  subst s
  rcases hs with l | r'
  · exact first (by rw [l,B.label_center])
  exact second (by rw [r',B.label_center])

theorem next_live (j : Fin c.k) (center : ¬ (c.C.left j).isLeft = true)
    (t : Test n m) (ht : t ∈ B.nextOut H U i c j) :
    t ∈ B.C.visible B.word ∧ ∀ l, (c.C.left l).isLeft = true →
      t ≠ B.label (c.C.left l) ∧ t ≠ B.label (c.C.right l) := by
  rw [nextOut, ite_eq_right center, Finset.mem_erase, Finset.mem_erase] at ht
  obtain ⟨second, first, mem⟩ := ht
  refine ⟨Finset.mem_union_left _ mem, ?_⟩
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp mem
  intro l real
  obtain ⟨p,q,hp,hq,_⟩ := B.real_visit H U i c l real
  rw [hp,hq]
  exact ⟨B.inherited_avoid H U i c center first second (Or.inl hp),
    B.inherited_avoid H U i c center first second (Or.inr hq)⟩

theorem next_center (j : Fin c.k) (center : ¬ (c.C.left j).isLeft = true) :
    Dual.Visit {B.C.markSet B.word} (B.label (c.C.left j)) (B.label (c.C.right j))
      ((if B.bits U i (c.C.left j) then 1 else 0) +
       (if B.bits U i (c.C.right j) then 1 else 0)) (B.nextOut H U i c j) := by
  obtain ⟨r,s,hr,hs,eq⟩ := B.center_visit H U i c j center
  have ne : r ≠ s := fun e => c.C.separate j j (by rw [hr,hs,e])
  have one : ((if B.bits U i (.inr r) then 1 else 0) +
      (if B.bits U i (.inr s) then 1 else 0) : ZMod 2) = 1 := by
    rcases eq with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp [bits,h]
  rw [nextOut, ite_eq_right center, hr, hs, one, B.label_center, B.label_center]
  exact Dual.Visit.center _ (Finset.mem_singleton_self _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ((B.C.mark_injective B.word B.same).ne ne)

theorem next_separate (j t : Fin c.k) (hj : (c.C.left j).isLeft = true)
    (ht : (c.C.left t).isLeft = true) (ne : j ≠ t) :
    B.label (c.C.left j) ≠ B.label (c.C.left t) ∧
    B.label (c.C.left j) ≠ B.label (c.C.right t) ∧
    B.label (c.C.right j) ≠ B.label (c.C.right t) := by
  obtain ⟨p,q,hp,hq,_⟩ := B.real_visit H U i c j hj
  obtain ⟨x,y,hx,hy,_⟩ := B.real_visit H U i c t ht
  rw [hp,hq,hx,hy]
  refine ⟨B.label_inj.ne ?_,B.label_inj.ne ?_,B.label_inj.ne ?_⟩
  · intro e
    exact c.C.left_inj.ne ne (by rw [hp,hx,e])
  · intro e
    exact c.C.separate j t (by rw [hp,hy,e])
  · intro e
    exact c.C.right_inj.ne ne (by rw [hq,hy,e])

/-- The trace supplies a row of a valid contraction on the frontier
of the first cycle, whether or not its center lies on the new trace. -/
theorem next_recipe :
    Recipe W {B.C.markSet B.word} (B.C.visible B.word)
      (fun j => B.label (c.C.left j)) (fun j => B.label (c.C.right j))
      (fun j => if B.bits U i (c.C.left j) then 1 else 0)
      (fun j => if B.bits U i (c.C.right j) then 1 else 0)
      (CycleOdd.Trace.successor c.k) (fun j => (c.C.left j).isLeft = true)
      (B.nextOut H U i c) := by
  refine ⟨B.C.first_history B.word B.same B.single,B.label_size,?_,
    B.next_separate H U i c,B.next_center H U i c,B.next_live H U i c,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hl,hr,ne,gate⟩ := B.next_site H U i c j hj
    exact ⟨hl,hr,ne,gate,by rw [nextOut,ite_eq_left hj]⟩
  · intro j t hj ht ne
    exact (ne (B.center_unique H U i c hj ht)).elim
  · intro Y agree j
    have eq := B.label_wires Y agree (c.C.right j)
    rw [c.C.wire] at eq
    exact eq
  have pos := c.positive
  let j : Fin c.k := ⟨c.k - 1,by omega⟩
  have last (t : Fin c.k) :
      B.bits U i (c.C.right t) ≠ B.bits U i (c.C.left (CycleOdd.Trace.successor c.k t)) ↔
      t = j := by
    have h := c.last t
    rw [c.C.wire] at h
    change B.bits U i (c.C.right t) ≠ B.bits U i (c.C.left (CycleOdd.next t)) ↔ _
    rw [h,Fin.ext_iff]
    change t.val + 1 = c.k ↔ t.val = c.k - 1
    omega
  refine ⟨j,?_,?_⟩
  · exact (by decide : ∀ a b : Bool, a ≠ b →
      (if a then (1 : ZMod 2) else 0) ≠ (if b then 1 else 0)) _ _ ((last j).mpr rfl)
  intro t ne
  rw [not_not.mp (mt (last t).mp ne)]

end TriangleFree.Search.FirstCycle
