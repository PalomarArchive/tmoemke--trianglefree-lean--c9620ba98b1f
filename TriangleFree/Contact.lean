-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Many
public import TriangleFree.Adjoin

@[expose] public section

/-!
A crossing joins the searches from two fresh marks. Reversing the
second search gives a leg with both ends on the center. The searches may
have started at the same mark.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

theorem Leg.edge_ends {P : Type*} {mate : P → P} {ok : P → Prop}
    {R : P → P → Prop} {p q : P} {l : ℕ} (leg : Leg mate ok R p q l) :
    (∃ x, R p x) ∧ (∃ y, R y q) := by
  induction leg with
  | last e => exact ⟨⟨_,e⟩,⟨_,e⟩⟩
  | cons e _ _ ih => exact ⟨⟨_,e⟩,ih.2⟩

namespace FirstCycle

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)

theorem active_root_turn (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    {i : Fin B.k} {p x : Port n m} (root : (B.active H i).Root p)
    (turn : Link B.dom H B.current p x) : p = B.C.left i := by
  apply root.resolve_right
  change p ≠ W.rev (B.C.left i)
  obtain ⟨j,rfl⟩ := CycleOdd.next_surjective B.k i
  rw [← B.C.wire,W.inv]
  exact fun e => B.active_retired H top j x (e ▸ turn)

/-- A crossing between the searches from specified marks gives a leg
between those very marks. Retired mates cannot supply either end. -/
theorem contact_at (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    {i j : Fin B.k} {x y : Port n m}
    (hx : (B.active H i).Input x) (hy : (B.active H j).Input y)
    (turn : Link B.dom H B.current x y) :
    ∃ l : ℕ, Leg W.rev (fun z => B.outside z ∧ aligned W B.current z)
      (Link B.dom H B.current) (B.C.left i) (B.C.left j) l := by
  obtain ⟨p,_,rp,w⟩ := hx.forward (.last turn)
  obtain ⟨q,l,rq,leg⟩ := hy.backward w
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := leg.edge_ends
  have ep := B.active_root_turn H top rp ha
  have eq := B.active_root_turn H top rq (Link.symm hb)
  exact ⟨l,ep ▸ eq ▸ leg⟩

theorem contact (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (cross : B.crossing H) :
    ∃ (i j : Fin B.k) (l : ℕ), Leg W.rev (fun z => B.outside z ∧ aligned W B.current z)
      (Link B.dom H B.current) (B.C.left i) (B.C.left j) l := by
  obtain ⟨x,y,⟨i,hx⟩,⟨j,hy⟩,turn⟩ := cross
  exact ⟨i,j,B.contact_at H top hx hy turn⟩

noncomputable section
open scoped Classical

/-- Before attaching the center, all former cycle ports are fixed. -/
def exteriorMate (z : Port n m) : Port n m := if B.outside z then W.rev z else z

theorem exteriorMate_inv : Function.Involutive B.exteriorMate := by
  intro z
  by_cases off : B.outside z
  · rw [exteriorMate, exteriorMate, ite_eq_left off, ite_eq_left (B.outside_mate off), W.inv z]
  simp [exteriorMate,off]

theorem exteriorMate_left (i : Fin B.k) : B.exteriorMate (B.C.left i) = B.C.left i := by
  have inside : ¬ B.outside (B.C.left i) := fun h => (h i).1 rfl
  simp [exteriorMate,inside]

abbrev centerMate := newMate B.C.left B.exteriorMate

theorem centerMate_inv : Function.Involutive B.centerMate :=
  newMate_involutive B.C.left_inj B.exteriorMate_inv B.exteriorMate_left

theorem centerMate_mark (j : Fin B.k) : B.centerMate (.inl (B.C.left j)) = .inr j :=
  newMate_mark B.C.left_inj _ j

theorem centerMate_outside {p : Port n m} (off : B.outside p) :
    B.centerMate (.inl p) = .inl (W.rev p) := by
  rw [centerMate,newMate_other (fun j => (off j).1)]
  simp [exteriorMate,off]

theorem centerMate_retired (j : Fin B.k) :
    B.centerMate (.inl (B.C.right j)) = .inl (B.C.right j) := by
  have inside : ¬ B.outside (B.C.right j) := fun h => (h j).2 rfl
  rw [centerMate,newMate_other (fun i => (B.C.separate i j).symm)]
  simp [exteriorMate,inside]

/-- At the center itself the reference is the singleton at mark i.
A single turn can move the singleton to any other mark. -/
def centerBit (i : Fin B.k) : Port n m ⊕ Fin B.k → Bool :=
  Sum.elim (fun p => B.current p.1 p.2) (fun j => decide (j = i))

abbrev centerAligned (i : Fin B.k) (z : Port n m ⊕ Fin B.k) :=
  B.centerBit i z = B.centerBit i (B.centerMate z)

abbrev centerTurn (i : Fin B.k) :=
  Extend (Link B.dom H B.current) (fun j u => (j = i ∧ u ≠ i) ∨ (u = i ∧ j ≠ i))

theorem center_mark (i j : Fin B.k) :
    B.centerAligned i (.inl (B.C.left j)) ↔ j ≠ i := by
  rw [centerAligned,B.centerMate_mark]
  simp [centerBit,B.zero]

/-- The selected wire disagrees. All other disagreements are exactly
those on exterior target wires. -/
theorem center_faults (i : Fin B.k) (z : Port n m ⊕ Fin B.k) :
    ¬ B.centerAligned i z ↔ z = .inl (B.C.left i) ∨ z = .inr i ∨
      ∃ p, z = .inl p ∧ B.outside p ∧ p ∈ D := by
  cases z with
  | inr j =>
    change (¬ decide (j = i) = B.current (B.C.left j).1 (B.C.left j).2) ↔ _
    simp [B.zero]
  | inl p =>
    by_cases mark : ∃ j, p = B.C.left j
    · obtain ⟨j,rfl⟩ := mark
      have inside : ¬ B.outside (B.C.left j) := fun h => (h j).1 rfl
      simp [B.center_mark,B.C.left_inj.eq_iff,inside]
    by_cases retired : ∃ j, p = B.C.right j
    · obtain ⟨j,rfl⟩ := retired
      have inside : ¬ B.outside (B.C.right j) := fun h => (h j).2 rfl
      simp [centerAligned,B.centerMate_retired,(B.C.separate i j).symm,inside]
    have off : B.outside p :=
      fun j => ⟨fun e => mark ⟨j,e⟩,fun e => retired ⟨j,e⟩⟩
    rw [centerAligned,B.centerMate_outside off]
    simpa [centerBit,(off i).1,and_iff_right off,mem_faults] using B.outside_faults p off

theorem center_leg (i : Fin B.k) {p q : Port n m} {l : ℕ}
    (leg : Leg W.rev (fun z => B.outside z ∧ aligned W B.current z)
      (Link B.dom H B.current) p q l) :
    Leg B.centerMate (B.centerAligned i) (B.centerTurn H i) (.inl p) (.inl q) l := by
  induction leg with
  | last e => exact .last e
  | @cons a b _ _ e good _ ih =>
    refine Leg.cons (q := Sum.inl b) ?_ ?_ ?_
    · exact e
    · rw [centerAligned,B.centerMate_outside good.1]
      exact good.2
    rw [B.centerMate_outside good.1]
    exact ih

/-- For distinct marks, close the leg by one turn at the center.
The resulting walk starts and ends at opposite ends of the only
disagreement on it. -/
theorem through_center {i j : Fin B.k} {l : ℕ} (ne : j ≠ i)
    (leg : Leg W.rev (fun z => B.outside z ∧ aligned W B.current z)
      (Link B.dom H B.current) (B.C.left i) (B.C.left j) l) :
    ¬ B.centerAligned i (.inl (B.C.left i)) ∧
      Leg B.centerMate (B.centerAligned i) (B.centerTurn H i)
        (.inl (B.C.left i)) (B.centerMate (.inl (B.C.left i))) (l+1) := by
  refine ⟨fun h => (B.center_mark i i).mp h rfl,?_⟩
  apply (B.center_leg H i leg).snoc ((B.center_mark i j).mpr ne)
  rw [B.centerMate_mark,B.centerMate_mark]
  exact Or.inr ⟨rfl,ne⟩

/-- A crossing gives a return in the enlarged network, including the
case of a return to the same mark, which needs no turn at the center. -/
theorem center_return (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (cross : B.crossing H) :
    ∃ (i : Fin B.k) (t : Port n m ⊕ Fin B.k) (l : ℕ),
      ¬ B.centerAligned i (.inl (B.C.left i)) ∧
      (t = .inl (B.C.left i) ∨ t = B.centerMate (.inl (B.C.left i))) ∧
      Leg B.centerMate (B.centerAligned i) (B.centerTurn H i) (.inl (B.C.left i)) t l := by
  obtain ⟨i,j,l,leg⟩ := B.contact H top cross
  by_cases eq : j = i
  · subst j
    exact ⟨i,_,l,fun h => (B.center_mark i i).mp h rfl, .inl rfl,B.center_leg H i leg⟩
  obtain ⟨bad,walk⟩ := B.through_center H eq leg
  exact ⟨i,_,l+1,bad,.inr rfl,walk⟩

/-- The extra equation needed on the real marks is exactly the zero
sum supplied by variations of a singleton at the center. -/
theorem center_generic (i : Fin B.k)
    (gen : ∀ z, Variation (Link B.dom H B.current) (portSign B.current) z →
      (∀ p, z p = z (B.exteriorMate p)) → (∑ j, z (B.C.left j)) = 0 →
      ∀ p, ¬Odd (z p)) :
    Generic (B.centerTurn H i) (fun z => CycleOdd.sgn (B.centerBit i z)) B.centerMate := by
  let t (j : Fin B.k) : ℤ := if j = i then -1 else 1
  have eq : (fun z => CycleOdd.sgn (B.centerBit i z)) = Sum.elim (portSign B.current) t := by
    funext z
    cases z with
    | inl p => rfl
    | inr j => simp [centerBit,CycleOdd.sgn,t]
  rw [eq]
  apply adjoin_generic B.exteriorMate_left _ gen
  rintro j u (⟨rfl,ne⟩ | ⟨rfl,ne⟩) <;> simp [t,ne]

end
end FirstCycle

namespace SingletonGate

variable {k : ℕ}

def state (i : Fin k) : Word k := fun j => decide (j = i)

def words (k : ℕ) : Finset (Word k) := Finset.univ.image state

theorem peak (i : Fin k) : MaxWord (words k) (fun _ => (0 : ℝ)) (state i) :=
  ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),fun _ _ => le_rfl⟩

theorem move {i j : Fin k} (ne : i ≠ j) : flip (state i) i j = state j := by
  funext x
  by_cases a : x = i
  · subst x
    simp [state,flip,ne]
  by_cases b : x = j
  · subst x
    simp [state,flip,ne.symm]
  simp [state,flip,a,b]

/-- At the zero score all singleton words maximize, and each pair of
distinct singletons exchanges its two differing coordinates. -/
theorem exchange (k : ℕ) : Exchange (words k) (fun _ => (0 : ℝ)) := by
  rintro X hx Y hy a h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have ne : i ≠ j := fun e => h (by rw [e])
  have swap : flip (state j) i j = state i := by
    rw [← move ne.symm]
    funext b
    simp [flip,or_comm]
  by_cases e : a = i
  · subst a
    refine ⟨j,ne.symm,by simp [state,ne.symm],?_,?_,le_rfl⟩
    · rw [move ne]
      exact (peak j).1
    rw [swap]
    exact (peak i).1
  have eq : a = j := by
    by_contra hn
    simp [state,hn,e] at h
  subst a
  refine ⟨i,ne,by simp [state,ne],?_,?_,le_rfl⟩
  · rw [show flip (state i) j i = state j from by
      rw [← move ne]; funext b; simp [flip,or_comm]]
    exact (peak j).1
  rw [move ne.symm]
  exact (peak i).1

theorem turn_iff (i a b : Fin k) :
    Turn (words k) (fun _ => (0 : ℝ)) (state i) a b ↔
      (a = i ∧ b ≠ i) ∨ (b = i ∧ a ≠ i) := by
  constructor
  · rintro ⟨ne,mem,_⟩
    by_cases ha : a = i
    · exact .inl ⟨ha,fun e => ne (ha.trans e.symm)⟩
    by_cases hb : b = i
    · exact .inr ⟨hb,ha⟩
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp mem
    have first : a = j := by simpa [state,flip,ha] using congrFun e a
    have orig : i = j := by simpa [state,flip,Ne.symm ha,Ne.symm hb] using congrFun e i
    exact (ha (first.trans orig.symm)).elim
  rintro (⟨rfl,ne⟩ | ⟨rfl,ne⟩)
  · exact ⟨ne.symm, (move ne.symm).symm ▸ peak b⟩
  exact turn_symm ⟨ne.symm, (move ne.symm).symm ▸ peak a⟩

end SingletonGate

/-- At the adjoined center the edge relation is the actual turn
relation of its singleton table. -/
theorem FirstCycle.center_turn_iff {n m : ℕ} {S : Domain n m} {G : Table n m ℝ}
    {D : Finset (Port n m)} {W : Wires n m} (B : FirstCycle W S G D)
    (H : Table n m ℝ) (i a b : Fin B.k) :
    B.centerTurn H i (.inr a) (.inr b) ↔
      Turn (SingletonGate.words B.k) (fun _ => (0 : ℝ)) (SingletonGate.state i) a b :=
  (SingletonGate.turn_iff i a b).symm

end TriangleFree.Search
