-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchKeep

@[expose] public section

/-!
Absorption joins a mark of the absorbed row to a second, nonempty
test at its gate. Thus the new row strictly contains that mark on
one test. This relation is read from the rows themselves. The
frontier condition prevents any history from creating such a child
after its parent, even if the remaining insertions are reordered.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {π : Fin n → Finset (GateKey m)}
    {T : X.L.Round k} {r : Port n m} {g : Finset (Port n m)} {R : Family n m}

def Below (child parent : Row n m) : Prop :=
  ∃ x ∈ child, ∃ y ∈ parent, x.1 = y.1 ∧ x.2.1.Nonempty ∧ x.2.1 ⊂ y.2.1

def Lower (R : Family n m) (Z : Position W D K) : Prop :=
  ∀ child ∈ Z.H, ∀ parent ∈ R, Below child parent → child ∈ R

theorem Step.below (step : X.Step T Y r) (active : g ∈ X.L.groups)
    (used : g ∉ T.untouched) :
    Below (g.image X.B.frame.lab) (T.newRow X.B X.A X.c) := by
  obtain ⟨i,hi⟩ : ∃ i, T.visit i = some g := by
    by_contra no
    exact used (T.mem_untouched.mpr ⟨active,not_exists.mp no⟩)
  obtain ⟨_,_,_,p,hp,_,right⟩ := T.center i g hi
  let j := CycleOdd.next i
  have hl : T.C.left j = .inl p := by
    rw [show j = CycleOdd.next i from rfl,← T.C.wire,right]
    exact ite_eq_left (show X.L.marked p from ⟨g,active,hp⟩)
  obtain ⟨_,q,_,hr⟩ := T.real j (T.is_real hl)
  let E := X.B.frame
  have pl := T.live_left hl
  have qr := T.live_right hr
  have same := (E.gate p pl).trans ((step.allowed.gate j p q hl hr).trans (E.gate q qr).symm)
  have ne : E.lab p ≠ E.lab q := fun e => T.C.separate j j
    (by rw [hl,hr,E.inj p q pl qr e])
  have dj := E.hist.valid.2.separate _ (E.mem p pl) _ (E.mem q qr) ne same
  obtain ⟨x,hx⟩ := E.size _ (E.mem q qr)
  refine ⟨E.lab p,Finset.mem_image_of_mem _ hp,T.renew E.lab X.bits p,
    Finset.mem_image_of_mem _ (T.fresh_of_left hl),?_⟩
  rw [T.renew_left E.lab X.bits hl,Layout.Round.merged,hl,hr]
  exact ⟨rfl,E.size _ (E.mem p pl),Finset.subset_union_left,fun rev =>
    Finset.disjoint_left.mp dj (rev (Finset.mem_union_right _ hx)) hx⟩

theorem Step.not_below_old (step : X.Step T Y r) {parent : Row n m} (old : parent ∈ X.H) :
    ¬Below (T.newRow X.B X.A X.c) parent := by
  rintro ⟨x,hx,y,hy,gate,⟨a,ha⟩,proper⟩
  have lab : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by rw [step.labels]; rfl
  rw [← lab] at hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  have mem : parent ∈ Y.H := by rw [step.row]; exact Finset.mem_insert_of_mem old
  have live := Y.B.frame.mem p (Y.L.live_mark step.fresh_group hp)
  rcases Y.B.frame.hist.valid.2.old _ mem _ hy _ live gate.symm with sub | dj
  · exact proper.2 sub
  exact Finset.disjoint_left.mp dj (proper.1 ha) ha

theorem GateStack.prefix_closed (path : X.GateStack π Z) : Lower X.H Z := by
  induction path with
  | start => exact fun _ h _ _ _ => h
  | move _ _ ih => exact ih
  | push prev step _ ih =>
    intro child hc parent hp nest
    rw [step.row] at hc
    rcases Finset.mem_insert.mp hc with rfl | old
    · exact (step.not_below_old (prev.subset hp) nest).elim
    exact ih child old parent hp nest

theorem Lower.extend (low : Lower R X) (path : X.GateStack π Z) (incl : R ⊆ X.H) :
    Lower R Z :=
  fun c hc p hp h => low c (path.prefix_closed c hc p (incl hp) h) p hp h

theorem Lower.inter (low : Lower R Z) (sub : Y.H ⊆ Z.H) : Lower (R ∩ Y.H) Y :=
  fun c hc p hp h => Finset.mem_inter.mpr ⟨low c (sub hc) p (Finset.mem_inter.mp hp).1 h,hc⟩

theorem AbsorbsOnly.of_lower (low : Lower R Z)
    (limit : ∀ a ∈ Z.H, a ∉ X.H → a ∈ R) : X.AbsorbsOnly π Z R := by
  intro U V j S p prev step keys tail h mem used
  have parent : S.newRow U.B U.A U.c ∈ Z.H :=
    tail.subset (by rw [step.row]; exact Finset.mem_insert_self _ _)
  have child := ((GateStack.push .start step keys).append tail).keep_row mem
  exact low _ child _ (limit _ parent (fun e => step.new (prev.subset e))) (step.below mem used)

end TriangleFree.Search.Position
