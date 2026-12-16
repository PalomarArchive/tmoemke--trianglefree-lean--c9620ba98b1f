-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Branches
public import TriangleFree.Unwind
public import TriangleFree.FirstProjection

@[expose] public section

/-!
Expansion of a projected trace with a single marked visit. Different
visits can occur at one gate. We use the product of the turn components
to justify making all the required reversals simultaneously.
-/
namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Dual TriangleFree.Search

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    {n m k : ℕ} {W : Wires n m} {S : Domain n m} {G : Table n m 𝕂}
    {A B : Assignment n m}

/-- A turn at the reference is available at a maximizer agreeing with
the reference on the whole component of the turn. -/
theorem link_of_component_eq (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (G v) (A v)) (hb : ∀ v, MaxWord (S v) (G v) (B v))
    {x y : Port n m} (t : Link S G A x y)
    (agree : ∀ z, Relation.EqvGen (Link S G A) x z → B z.1 z.2 = A z.1 z.2) :
    Link S G B x y := by
  let D := turnBlock (S x.1) (G x.1) (A x.1) x.2
  have hc : TurnClosed (S x.1) (G x.1) (B x.1) D :=
    turnClosed_transfer (h _) (ha _) (hb _) (turnBlock_closed _ _ _ _)
  have he : flip (B x.1) x.2 y.2 = splice (B x.1) (flip (A x.1) x.2 y.2) D := by
    funext a
    by_cases hm : a ∈ D
    · have eq : B x.1 a = A x.1 a :=
        agree (x.1,a) (component_link ((mem_turnBlock _ _).mp hm))
      simp [splice, hm, flip, eq]
    have hx : a ≠ x.2 := fun e => hm (e.symm ▸ turnBlock_self _ _ _ _)
    have hy : a ≠ y.2 := fun e => hm (e.symm ▸
      (mem_turnBlock _ _).mpr (Relation.EqvGen.rel _ _ t.2))
    simp [splice, hm, flip, hx, hy]
  exact ⟨t.1,t.2.1,he.symm ▸ max_splice (h _) (hb _) t.2.2 hc⟩

variable (C : Trace W.rev k)

/-- Simultaneous tight reversals of pairs in distinct components. -/
theorem reverse_visits (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (G v) (A v))
    (ht : ∀ i, Link S G A (C.left i) (C.right i))
    (distinct : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (hb : ∀ v, MaxWord (S v) (G v) (B v))
    (T : Finset (Fin k)) (can : ∀ i ∈ T, Link S G B (C.left i) (C.right i)) :
    ∃ Y : Assignment n m, (∀ v, MaxWord (S v) (G v) (Y v)) ∧
      (∀ i, Y (C.left i).1 (C.left i).2 =
        xor (B (C.left i).1 (C.left i).2) (decide (i ∈ T))) ∧
      (∀ i, Y (C.right i).1 (C.right i).2 =
        xor (B (C.right i).1 (C.right i).2) (decide (i ∈ T))) ∧
      ∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) → Y z.1 z.2 = B z.1 z.2 := by
  classical
  let hit (z : Port n m) := ∃ i ∈ T, z = C.left i ∨ z = C.right i
  let Y : Assignment n m := fun v a => if hit (v,a) then !(B v a) else B v a
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro v
    apply (max_components (h v) (ha v) _).mpr
    intro a
    let D := turnBlock (S v) (G v) (A v) a
    let visits (i : Fin k) := i ∈ T ∧ (C.left i).1 = v ∧
      Relation.EqvGen (Link S G A) (C.left i) (v,a)
    have which {b} (hm : b ∈ D) {j} (hj : j ∈ T)
        (eq : (v,b) = C.left j ∨ (v,b) = C.right j) : visits j := by
      have path : Relation.EqvGen (Link S G A) (v,b) (v,a) :=
        .symm _ _ (component_link ((mem_turnBlock _ _).mp hm))
      rcases eq with e | e
      · exact ⟨hj, congrArg Prod.fst e.symm, by rw [← e]; exact path⟩
      · exact ⟨hj, (ht j).1.trans (congrArg Prod.fst e.symm),
          .trans _ _ _ (ht j).connected (by rw [← e]; exact path)⟩
    by_cases some : ∃ i, visits i
    · obtain ⟨i,hi,eq,p⟩ := some
      have good := (can i hi).2.2
      rw [eq] at good
      refine ⟨_,good,?_⟩
      intro b hm
      have iff_hit : hit (v,b) ↔ b = (C.left i).2 ∨ b = (C.right i).2 := by
        constructor
        · rintro ⟨j,hj,e⟩
          have same := distinct i j (.trans _ _ _ p (.symm _ _ (which hm hj e).2.2))
          subst j
          exact e.imp (congrArg Prod.snd) (congrArg Prod.snd)
        intro e
        exact ⟨i,hi,e.imp (Prod.ext eq.symm) (Prod.ext (eq.symm.trans (ht i).1))⟩
      simp only [Y, flip, iff_hit]
    refine ⟨_,hb v,?_⟩
    intro b hm
    have off : ¬hit (v,b) := by
      rintro ⟨j,hj,e⟩
      exact some ⟨j,which hm hj e⟩
    simp [Y,off]
  · intro i
    have iff_hit : hit (C.left i) ↔ i ∈ T := by simp [hit,C.separate,C.left_inj.eq_iff]
    change (if hit (C.left i) then _ else _) = _
    by_cases e : i ∈ T <;> simp [iff_hit,e]
  · intro i
    have iff_hit : hit (C.right i) ↔ i ∈ T := by
      simp [hit, fun j => (C.separate j i).symm, C.right_inj.eq_iff]
    change (if hit (C.right i) then _ else _) = _
    by_cases e : i ∈ T <;> simp [iff_hit,e]
  intro z hz
  have off : ¬hit z := by
    rintro ⟨i,_,e⟩
    exact e.elim (hz i).1 (hz i).2
  change (if hit z then _ else _) = _
  rw [ite_eq_right off]

/-- Equality of all unprojected entries and all visit parities determines
the projected assignment. -/
theorem first_project_eq (A : Assignment n m) (same : ∀ i, (C.left i).1 = (C.right i).1)
    {Y : Assignment n m}
    (off : ∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) → Y z.1 z.2 = B z.1 z.2)
    (pair : ∀ i, xor (Y (C.left i).1 (C.left i).2) (Y (C.right i).1 (C.right i).2) =
      xor (B (C.left i).1 (C.left i).2) (B (C.right i).1 (C.right i).2)) :
    C.firstProject A same Y = C.firstProject A same B := by
  suffices ∀ z : Port n m, C.firstProject A same Y z.1 z.2 = C.firstProject A same B z.1 z.2
    from funext fun v => funext fun a => this (v,a)
  intro z
  by_cases l : ∃ i, z = C.left i
  · obtain ⟨i,rfl⟩ := l
    rw [C.first_project_mark, C.first_project_mark, pair i]
  by_cases r : ∃ i, z = C.right i
  · obtain ⟨i,rfl⟩ := r
    rw [C.first_project_erased, C.first_project_erased]
  have outside : ∀ i, z ≠ C.left i ∧ z ≠ C.right i :=
    fun i => ⟨fun e => l ⟨i,e⟩,fun e => r ⟨i,e⟩⟩
  rw [C.first_project_outside A same Y z outside, C.first_project_outside A same B z outside]
  exact off z outside

/-- A lift with exactly one marked visit can be made consistent on every
wire of the trace if all the unmarked pairs can be reversed at the lift. -/
theorem first_lift_of_turn (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (G v) (A v))
    (ht : ∀ i, Link S G A (C.left i) (C.right i))
    (distinct : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (unique : ∃ i, A (C.right i).1 (C.right i).2 ≠
        A (W.rev (C.right i)).1 (W.rev (C.right i)).2 ∧
      ∀ j, j ≠ i → A (C.right j).1 (C.right j).2 =
        A (W.rev (C.right j)).1 (W.rev (C.right j)).2)
    (p : Fin k) (hb : ∀ v, MaxWord (S v) (G v) (B v))
    (mark : ∀ i, C.firstProject A (fun j => (ht j).1) B (C.left i).1 (C.left i).2 =
      decide (i = p))
    (can : ∀ i, i ≠ p → Link S G B (C.left i) (C.right i)) :
    ∃ Y : Assignment n m, (∀ v, MaxWord (S v) (G v) (Y v)) ∧
      (∀ i, Y (C.right i).1 (C.right i).2 = Y (W.rev (C.right i)).1 (W.rev (C.right i)).2) ∧
      (∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) → Y z.1 z.2 = B z.1 z.2) ∧
      Y (C.left p).1 (C.left p).2 = B (C.left p).1 (C.left p).2 ∧
      Y (C.right p).1 (C.right p).2 = B (C.right p).1 (C.right p).2 ∧
      C.firstProject A (fun j => (ht j).1) Y = C.firstProject A (fun j => (ht j).1) B := by
  obtain ⟨L,R,lp,wire,change⟩ := C.unwind A unique p (B (C.left p).1 (C.left p).2)
  have pair (i) : xor (L i) (R i) =
      xor (B (C.left i).1 (C.left i).2) (B (C.right i).1 (C.right i).2) := by
    have e := mark i
    rw [C.first_project_mark] at e
    exact Bool.xor_right_inj.mp ((change i).trans e.symm)
  let T := Finset.univ.filter fun i => L i ≠ B (C.left i).1 (C.left i).2
  have hp : p ∉ T := by simp [T,lp]
  obtain ⟨Y,hy,yl,yr,off⟩ := C.reverse_visits h ha ht distinct hb T
    (fun i hi => can i (fun e => hp (e ▸ hi)))
  have left (i) : Y (C.left i).1 (C.left i).2 = L i := by
    rw [yl]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ x y : Bool, xor x (decide (y ≠ x)) = y) _ _
  have right (i) : Y (C.right i).1 (C.right i).2 = R i := by
    rw [yr]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ a b x y : Bool, xor a b = xor x y →
      xor y (decide (a ≠ x)) = b) _ _ _ _ (pair i)
  refine ⟨Y,hy,?_,off,(left p).trans lp,?_,C.first_project_eq _ _ off ?_⟩
  · intro i
    rw [C.wire, right, left, wire]
  · simp [yr,hp]
  · intro i
    rw [left,right,pair]

/-- It suffices for the lift to agree with the reference on the components
of all unmarked visits. The marked pair itself keeps its lifted orientation. -/
theorem first_lift (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (G v) (A v))
    (ht : ∀ i, Link S G A (C.left i) (C.right i))
    (distinct : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (unique : ∃ i, A (C.right i).1 (C.right i).2 ≠
        A (W.rev (C.right i)).1 (W.rev (C.right i)).2 ∧
      ∀ j, j ≠ i → A (C.right j).1 (C.right j).2 =
        A (W.rev (C.right j)).1 (W.rev (C.right j)).2)
    (p : Fin k) (hb : ∀ v, MaxWord (S v) (G v) (B v))
    (mark : C.firstProject A (fun j => (ht j).1) B (C.left p).1 (C.left p).2 = true)
    (agree : ∀ i, i ≠ p → ∀ z, Relation.EqvGen (Link S G A) (C.left i) z →
      B z.1 z.2 = A z.1 z.2) :
    ∃ Y : Assignment n m, (∀ v, MaxWord (S v) (G v) (Y v)) ∧
      (∀ i, Y (C.right i).1 (C.right i).2 = Y (W.rev (C.right i)).1 (W.rev (C.right i)).2) ∧
      (∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) → Y z.1 z.2 = B z.1 z.2) ∧
      Y (C.left p).1 (C.left p).2 = B (C.left p).1 (C.left p).2 ∧
      Y (C.right p).1 (C.right p).2 = B (C.right p).1 (C.right p).2 ∧
      C.firstProject A (fun j => (ht j).1) Y = C.firstProject A (fun j => (ht j).1) B := by
  apply C.first_lift_of_turn h ha ht distinct unique p hb
  · intro i
    by_cases eq : i = p
    · subst i
      simpa using mark
    rw [C.first_project_mark, agree i eq _ (.refl _), agree i eq _ (ht i).connected,
      Bool.xor_self, decide_eq_false eq]
  · exact fun i ne => link_of_component_eq h ha hb (ht i) (agree i ne)

/-- If the parity is unchanged and the rest of the component agrees with
the reference, both orientations of the pair are tight. -/
theorem link_of_component_outside (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (G v) (A v)) (hb : ∀ v, MaxWord (S v) (G v) (B v))
    {x y : Port n m} (t : Link S G A x y)
    (pair : xor (A x.1 x.2) (A y.1 y.2) = xor (B x.1 x.2) (B y.1 y.2))
    (agree : ∀ z, Relation.EqvGen (Link S G A) x z → z ≠ x → z ≠ y →
      B z.1 z.2 = A z.1 z.2) :
    Link S G B x y := by
  by_cases e : B x.1 x.2 = A x.1 x.2
  · apply link_of_component_eq h ha hb t
    intro z path
    by_cases ex : z = x
    · exact ex.symm ▸ e
    by_cases ey : z = y
    · subst z
      rw [e] at pair
      exact (Bool.xor_right_inj.mp pair).symm
    exact agree z path ex ey
  have neg := (by decide : ∀ a b c d : Bool, xor a b = xor c d → c ≠ a →
    (!c) = a ∧ (!d) = b) _ _ _ _ pair e
  let D := turnBlock (S x.1) (G x.1) (A x.1) x.2
  have hc : TurnClosed (S x.1) (G x.1) (B x.1) D :=
    turnClosed_transfer (h _) (ha _) (hb _) (turnBlock_closed _ _ _ _)
  have he : flip (B x.1) x.2 y.2 = splice (B x.1) (A x.1) D := by
    funext a
    by_cases ex : a = x.2
    · subst a
      have mem : x.2 ∈ D := turnBlock_self _ _ _ _
      simp [splice, mem, flip, neg.1]
    by_cases ey : a = y.2
    · subst a
      have mem : y.2 ∈ D := (mem_turnBlock _ _).mpr (Relation.EqvGen.rel _ _ t.2)
      simp [splice, mem, flip, t.1, neg.2]
    by_cases hm : a ∈ D
    · have eq : B x.1 a = A x.1 a :=
        agree (x.1,a) (component_link ((mem_turnBlock _ _).mp hm))
          (fun eq => ex (congrArg Prod.snd eq)) (fun eq => ey (congrArg Prod.snd eq))
      simp [splice, hm, flip, ex, ey, eq]
    simp [splice, hm, flip, ex, ey]
  exact ⟨t.1,t.2.1,he.symm ▸ max_splice (h _) (hb _) (ha _) hc⟩

/-- The off-cycle bits in each unmarked component suffice for lifting.
Unmarked pairs may already have the reverse orientation. -/
theorem first_lift_of_outside (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (G v) (A v))
    (ht : ∀ i, Link S G A (C.left i) (C.right i))
    (distinct : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (unique : ∃ i, A (C.right i).1 (C.right i).2 ≠
        A (W.rev (C.right i)).1 (W.rev (C.right i)).2 ∧
      ∀ j, j ≠ i → A (C.right j).1 (C.right j).2 =
        A (W.rev (C.right j)).1 (W.rev (C.right j)).2)
    (p : Fin k) (hb : ∀ v, MaxWord (S v) (G v) (B v))
    (mark : ∀ i, C.firstProject A (fun j => (ht j).1) B (C.left i).1 (C.left i).2 =
      decide (i = p))
    (agree : ∀ i, i ≠ p → ∀ z, Relation.EqvGen (Link S G A) (C.left i) z →
      (∀ j, z ≠ C.left j ∧ z ≠ C.right j) → B z.1 z.2 = A z.1 z.2) :
    ∃ Y : Assignment n m, (∀ v, MaxWord (S v) (G v) (Y v)) ∧
      (∀ i, Y (C.right i).1 (C.right i).2 = Y (W.rev (C.right i)).1 (W.rev (C.right i)).2) ∧
      (∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) → Y z.1 z.2 = B z.1 z.2) ∧
      Y (C.left p).1 (C.left p).2 = B (C.left p).1 (C.left p).2 ∧
      Y (C.right p).1 (C.right p).2 = B (C.right p).1 (C.right p).2 ∧
      C.firstProject A (fun j => (ht j).1) Y = C.firstProject A (fun j => (ht j).1) B := by
  apply C.first_lift_of_turn h ha ht distinct unique p hb mark
  intro i ne
  apply link_of_component_outside h ha hb (ht i)
  · have e := mark i
    rw [C.first_project_mark, decide_eq_false ne] at e
    exact (by decide : ∀ x y : Bool, xor x y = false → x = y) _ _ e
  intro z path l r
  apply agree i ne z path
  intro j
  constructor
  · rintro rfl
    exact l (congrArg C.left (distinct i j path).symm)
  · rintro rfl
    have e := distinct i j (.trans _ _ _ path (.symm _ _ (ht j).connected))
    exact r (congrArg C.right e.symm)

/-- A consistent trace introduces no new faults on the remaining wires. -/
theorem faults_of_first_project {Y U : Assignment n m}
    {same : ∀ i, (C.left i).1 = (C.right i).1}
    (wire : ∀ i, Y (C.right i).1 (C.right i).2 = Y (W.rev (C.right i)).1 (W.rev (C.right i)).2)
    (proj : C.firstProject A same Y = U)
    (D : Finset (Port n m))
    (rest : ∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) →
      z ∈ faults W U → z ∈ D) : faults W Y ⊆ D := by
  intro z hz
  rw [mem_faults] at hz
  by_cases r : ∃ i, z = C.right i
  · obtain ⟨i,rfl⟩ := r
    exact (hz (wire i)).elim
  by_cases l : ∃ i, z = C.left i
  · obtain ⟨i,rfl⟩ := l
    obtain ⟨j,rfl⟩ := next_surjective k i
    rw [← C.wire, W.inv] at hz
    exact (hz (wire j).symm).elim
  have off : ∀ i, z ≠ C.left i ∧ z ≠ C.right i :=
    fun i => ⟨fun e => l ⟨i,e⟩,fun e => r ⟨i,e⟩⟩
  have rev : ∀ i, W.rev z ≠ C.left i ∧ W.rev z ≠ C.right i := by
    intro i
    constructor
    · obtain ⟨j,rfl⟩ := next_surjective k i
      rw [← C.wire]
      exact W.inv.injective.ne (off j).2
    · intro e
      apply (off (next i)).1
      rw [← C.wire, ← e, W.inv]
  apply rest z off
  rwa [mem_faults, ← proj, C.first_project_outside A same Y z off,
    C.first_project_outside A same Y _ rev]

/-- Lift a projected maximizer directly, attaining all original gate
maxima without introducing new faults outside the allowed set. -/
theorem first_lift_projected (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (G v) (A v))
    (ht : ∀ i, Link S G A (C.left i) (C.right i))
    (distinct : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (unique : ∃ i, A (C.right i).1 (C.right i).2 ≠
        A (W.rev (C.right i)).1 (W.rev (C.right i)).2 ∧
      ∀ j, j ≠ i → A (C.right j).1 (C.right j).2 =
        A (W.rev (C.right j)).1 (W.rev (C.right j)).2)
    (p : Fin k) {U : Assignment n m}
    (hu : ∀ v, MaxWord (C.firstDomain A (fun j => (ht j).1) S v)
      (C.firstScore A (fun j => (ht j).1) S G v) (U v))
    (mark : ∀ i, U (C.left i).1 (C.left i).2 = decide (i = p))
    (agree : ∀ i, i ≠ p → ∀ z, Relation.EqvGen (Link S G A) (C.left i) z →
      (∀ j, z ≠ C.left j ∧ z ≠ C.right j) → U z.1 z.2 = A z.1 z.2)
    (D : Finset (Port n m))
    (rest : ∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) →
      z ∈ faults W U → z ∈ D) :
    ∃ Y : Assignment n m, (∀ v, MaxWord (S v) (G v) (Y v)) ∧ faults W Y ⊆ D ∧
      C.firstProject A (fun j => (ht j).1) Y = U := by
  let same := fun j => (ht j).1
  choose B hb proj _ using fun v => (C.first_fiber A same S G v).lift (hu v)
  have e : C.firstProject A same B = U := funext proj
  have marks : ∀ i, C.firstProject A same B (C.left i).1 (C.left i).2 =
      decide (i = p) := by rwa [e]
  have off : ∀ i, i ≠ p → ∀ z, Relation.EqvGen (Link S G A) (C.left i) z →
      (∀ j, z ≠ C.left j ∧ z ≠ C.right j) → B z.1 z.2 = A z.1 z.2 := by
    intro i ne z path outside
    rw [← C.first_project_outside A same B z outside,e]
    exact agree i ne z path outside
  obtain ⟨Y,hy,wire,_,_,_,ey⟩ := C.first_lift_of_outside h ha ht distinct unique p hb marks off
  exact ⟨Y,hy,C.faults_of_first_project wire (ey.trans e) D rest,ey.trans e⟩

end TriangleFree.CycleOdd.Trace
