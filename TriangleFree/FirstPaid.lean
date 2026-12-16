-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FirstPrice
public import TriangleFree.FirstLift
public import TriangleFree.Pivot
public import TriangleFree.FirstFlex

@[expose] public section

/-!
Expansion at a positive fee. The charged gate table may fail exchange.
We use tightness of a single switch at the current lift, and preserve the
projection after each switch. This also covers repeated visits to a gate.
-/
namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Dual TriangleFree.Search

variable {n m k : ℕ} {W : Wires n m} (C : Trace W.rev k) (A : Assignment n m)
    (same : C.AtGates) {S : Domain n m} {H : Table n m ℝ}

theorem first_project_sw {B : Assignment n m} {i : Fin k}
    (e : Link S H B (C.left i) (C.right i)) :
    C.firstProject A same (Sw B (C.left i) (C.right i)) = C.firstProject A same B := by
  apply C.first_project_eq
  · intro z hz
    exact sw_other e (hz i).1 (hz i).2
  intro j
  by_cases eq : j = i
  · subst j
    rw [sw_first, sw_second e]
    exact (by decide : ∀ a b : Bool, xor (!a) (!b) = xor a b) _ _
  rw [sw_other e (C.left_inj.ne eq) (C.separate j i),
    sw_other e (C.separate i j).symm (C.right_inj.ne eq)]

/-- Orient any set of unmarked visits. The marked visits retain their
prescribed orientation, and the lift remains optimal at every gate. -/
theorem first_orient (B U : Assignment n m)
    (hb : ∀ v, MaxWord (S v) (H v) (B v))
    (proj : C.firstProject A same B = U)
    (flex : ∀ Y : Assignment n m, (∀ v, MaxWord (S v) (H v) (Y v)) →
      C.firstProject A same Y = U →
      ∀ i, U (C.left i).1 (C.left i).2 = false → Link S H Y (C.left i) (C.right i))
    (L : Word k)
    (fixed : ∀ i, U (C.left i).1 (C.left i).2 = true → B (C.left i).1 (C.left i).2 = L i)
    (T : Finset (Fin k)) :
    ∃ Y : Assignment n m, (∀ v, MaxWord (S v) (H v) (Y v)) ∧ C.firstProject A same Y = U ∧
      ∀ i, i ∈ T ∨ U (C.left i).1 (C.left i).2 = true → Y (C.left i).1 (C.left i).2 = L i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨B,hb,proj,by simpa using fixed⟩
  | @insert i T _ ih =>
    obtain ⟨Y,hy,ey,done⟩ := ih
    by_cases ok : Y (C.left i).1 (C.left i).2 = L i
    · refine ⟨Y,hy,ey,?_⟩
      intro j hj
      rcases hj with hj | hm
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ok
        exact done j (.inl hj)
      exact done j (.inr hm)
    have off : U (C.left i).1 (C.left i).2 = false :=
      Bool.eq_false_iff.mpr fun h => ok (done i (.inr h))
    have link := flex Y hy ey i off
    refine ⟨_,sw_peak hy link,(C.first_project_sw A same link).trans ey,?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j
      rw [sw_first]
      exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ ok
    rw [sw_other link (C.left_inj.ne eq) (C.separate j i)]
    exact done j (by simpa [eq] using hj)

/-- Lift the trace while keeping the orientation at its single mark.
No exchange hypothesis is needed for the score H. -/
theorem first_flexible_lift (one : C.Single A) (B U : Assignment n m)
    (hb : ∀ v, MaxWord (S v) (H v) (B v))
    (proj : C.firstProject A same B = U)
    (flex : ∀ Y : Assignment n m, (∀ v, MaxWord (S v) (H v) (Y v)) →
      C.firstProject A same Y = U →
      ∀ i, U (C.left i).1 (C.left i).2 = false → Link S H Y (C.left i) (C.right i))
    (marks : ∃! i, U (C.left i).1 (C.left i).2 = true)
    (D : Finset (Port n m))
    (rest : ∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) →
      z ∈ faults W U → z ∈ D) :
    ∃ Y : Assignment n m, (∀ v, MaxWord (S v) (H v) (Y v)) ∧ C.firstProject A same Y = U ∧
      faults W Y ⊆ D := by
  obtain ⟨p,hp,uniq⟩ := marks
  obtain ⟨L,R,lp,wire,change⟩ := C.unwind A one p (B (C.left p).1 (C.left p).2)
  have fixed (i) (hi : U (C.left i).1 (C.left i).2 = true) :
      B (C.left i).1 (C.left i).2 = L i := by
    rw [uniq i hi, lp]
  obtain ⟨Y,hy,ey,done⟩ := C.first_orient A same B U hb proj flex L fixed Finset.univ
  have left (i) : Y (C.left i).1 (C.left i).2 = L i :=
    done i (.inl (Finset.mem_univ _))
  have right (i) : Y (C.right i).1 (C.right i).2 = R i := by
    have e : C.firstProject A same Y (C.left i).1 (C.left i).2 = decide (i = p) := by
      rw [ey]
      by_cases eq : i = p
      · simp [eq,hp]
      rw [decide_eq_false eq]
      exact Bool.eq_false_iff.mpr fun h => eq (uniq i h)
    rw [C.first_project_mark, left] at e
    exact Bool.xor_right_inj.mp (Bool.xor_right_inj.mp (e.trans (change i).symm))
  refine ⟨Y,hy,ey,C.faults_of_first_project ?_ ey D rest⟩
  intro i
  rw [C.wire, right, left, wire]

variable (S : Domain n m) (G : Table n m ℝ) (π σ : Port n m → ℝ) (fee : ℝ)

section
variable (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0)
    (ha : ∀ v, MaxWord (S v) (priced G ∅ π 0 v) (A v))
    (ht : ∀ i, Link S (priced G ∅ π 0) A (C.left i) (C.right i))
    (keep : ∀ v, MaxWord (C.firstDomain A same S v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v))
      (C.firstProject A same A v))

include hzero in
theorem first_keep_peak (B : Assignment n m)
    (hb : ∀ v, MaxWord (S v) (priced G ∅ π 0 v) (B v))
    (top : ∀ v, MaxWord (C.firstDomain A same S v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v))
      (C.firstProject A same B v)) :
    ∀ v, MaxWord (S v) (priced G {C.markSet A} (π + σ) (fun _ => fee) v) (B v) :=
  fun v => C.first_priced_lift A same S G π σ fee hzero v (B v) (hb v).1
    ((C.first_fiber A same S (priced G ∅ π 0) v).tight (hb v)).2.symm (top v)

include hzero ha ht keep in
/-- The two orientations of each reference pair stay tight after the
price change because their projected words coincide. -/
theorem first_keep_link (i : Fin k) :
    Link S (priced G {C.markSet A} (π + σ) (fun _ => fee)) A (C.left i) (C.right i) := by
  have peak := C.first_keep_peak A same S G π σ fee hzero _ (sw_peak ha (ht i))
    (by rw [C.first_project_sw A same (ht i)]; exact keep)
  refine ⟨same i, (ht i).2.1, ?_⟩
  simpa only [Sw, ↓reduceIte] using peak (C.left i).1

include hzero ha ht keep in
/-- A positive fee allows all the switches required by the expansion,
even if several pairs belong to the same turn component. -/
theorem first_paid_lift (one : C.Single A) (pos : 0 < fee)
    (h : ∀ v, Exchange (S v) (G v))
    (U : Assignment n m)
    (hu : ∀ v, MaxWord (C.firstDomain A same S v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v)) (U v))
    (marks : ∃! i, U (C.left i).1 (C.left i).2 = true)
    (D : Finset (Port n m))
    (rest : ∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) →
      z ∈ faults W U → z ∈ D) :
    ∃ Y : Assignment n m,
      (∀ v, MaxWord (S v) (priced G {C.markSet A} (π + σ) (fun _ => fee) v) (Y v)) ∧
      C.firstProject A same Y = U ∧ faults W Y ⊆ D := by
  choose B hb proj _ using fun v => (C.first_priced_fiber A same S G π σ fee hzero v).lift (hu v)
  apply C.first_flexible_lift A same one B U hb (funext proj) _ marks D rest
  intro Y hy ey i hz
  have peak := C.first_keep_peak A same S G π σ fee hzero A ha keep
  have links := C.first_keep_link A same S G π σ fee hzero ha ht keep
  exact C.first_flex_priced A same S G (π + σ) fee pos h peak links Y hy i (by rwa [ey])

end

variable (one : C.Single A) (anti : ∀ p, π (W.rev p) = -π p)
    (skew : ∀ p, σ (W.rev p) = -σ p)
    (hzero : ∀ i, σ (C.left i) = 0 ∧ σ (C.right i) = 0)
    (pos : 0 < fee) (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (priced G ∅ π 0 v) (A v))
    (ht : ∀ i, Link S (priced G ∅ π 0) A (C.left i) (C.right i))
    (keep : ∀ v, MaxWord (C.firstDomain A same S v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v))
      (C.firstProject A same A v))
    (U : Assignment n m)
    (hu : ∀ v, MaxWord (C.firstDomain A same S v)
      (adjust (C.firstScore A same S (priced G ∅ π 0) v) (C.firstPrice σ fee v)) (U v))
    (marks : ∃! i, U (C.left i).1 (C.left i).2 = true)
    (rest : ∀ z : Port n m, (∀ i, z ≠ C.left i ∧ z ≠ C.right i) →
      U z.1 z.2 = U (W.rev z).1 (W.rev z).2)

include one anti skew hzero pos h ha ht keep hu marks rest

/-- A projected optimum agreeing outside the trace gives a terminal
history on the original instance with exactly the specified row and fee. -/
theorem first_paid_terminal :
    ∃ T : Terminal W S G, T.rows = {C.markSet A} ∧ T.adjustment = π + σ ∧
      T.charge (C.markSet A) = fee ∧ C.firstProject A same T.assignment = U := by
  obtain ⟨Y,hy,ey,ok⟩ := C.first_paid_lift A same S G π σ fee hzero ha ht keep
    one pos h U hu marks ∅ (fun z hz bad => ((mem_faults W U z).mp bad (rest z hz)).elim)
  have feas : Feasible W S Y :=
    ⟨fun v => (hy v).1, faults_empty.mp (Finset.subset_empty.mp ok)⟩
  have lift (v) : priced G ∅ π 0 v (Y v) =
      C.firstScore A same S (priced G ∅ π 0) v (C.firstProject A same Y v) := by
    have eq := ((C.first_priced_fiber A same S G π σ fee hzero v).tight (hy v)).2.symm
    rw [C.first_priced A same G π σ fee hzero, adjust] at eq
    exact add_right_cancel eq
  refine ⟨C.firstTerminal A same S G π σ fee one anti skew hzero pos.le Y feas
    (by rwa [ey]) lift (by rwa [ey]),rfl,rfl,rfl,ey⟩

theorem first_paid : Nonempty (Terminal W S G) := by
  obtain ⟨T,_⟩ := C.first_paid_terminal A same S G π σ fee one anti skew hzero pos h
    ha ht keep U hu marks rest
  exact ⟨T⟩

end TriangleFree.CycleOdd.Trace
