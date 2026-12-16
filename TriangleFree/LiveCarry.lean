-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveUnique
public import TriangleFree.FreshParity
public import TriangleFree.LivePhaseStart
public import TriangleFree.LiveDirection

@[expose] public section

/-!
Maintain a separate assignment for each unabsorbed center created in
the current phase. The old and new roots may differ. The projected
assignment uses exactly one new mark and preserves the fixed targets.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {U : Assignment n m} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {r : Port n m} {g : Finset (Port n m)}

structure Protected (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (g : Finset (Port n m)) (U : Assignment n m) : Prop
    extends X.Alternate g U where
  targets : ∀ p : Port n m,
    (U p.1 p.2 ≠ U (X.L.wire p).1 (X.L.wire p).2 ↔ (X.net a bad).Target (.inl p))
  fixed : ∀ p : Port n m, (X.net a bad).Target (.inl p) → U p.1 p.2 = X.A p.1 p.2

namespace Step
variable {T : X.L.Round k} (step : X.Step T Y r)
include step

theorem protects_new (ready : Y.Ready (.inl r) step.fresh_bad) :
    Y.Protected (.inl r) step.fresh_bad T.fresh Y.A :=
  ⟨step.alternate,fun p => (ready.center_targets (step.fresh_mark step.root) (.inl rfl) p).symm,
    fun _ _ => rfl⟩

/-- All old ordinary faults of the alternate assignment are just the
new ordinary faults and the bits there are as in the new reference. -/
theorem project_alternate (alt : X.Alternate g U) (stay : g ∈ T.untouched)
    (fault : ∀ p : Port n m, U p.1 p.2 ≠ U (X.L.wire p).1 (X.L.wire p).2 ↔
      Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2)
    (bits : ∀ p : Port n m, Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 →
      U p.1 p.2 = Y.A p.1 p.2) :
    Y.Alternate g (T.project X.A U) ∧ Y.SameOrdinary (T.project X.A U) := by
  let V := T.project X.A U
  have keep (p : Port n m) (off : T.away p) : V p.1 p.2 = U p.1 p.2 :=
    T.project_outside X.A U p off
  have matched (p : Port n m) (onCycle : ¬T.away p) :
      U p.1 p.2 = U (X.L.wire p).1 (X.L.wire p).2 :=
    not_ne_iff.mp fun h => onCycle (((step.ordinary p).mp ((fault p).mp h)).1)
  have fixed : Y.SameOrdinary V := by
    intro p
    have wire : Y.L.wire p = T.wire p := by rw [step.layout]; rfl
    by_cases ne : Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2
    · have kept (q : Port n m) (e : Y.A q.1 q.2 ≠ Y.A (Y.L.wire q).1 (Y.L.wire q).2) :
          V q.1 q.2 = Y.A q.1 q.2 := (keep q ((step.ordinary q).mp e).1).trans (bits _ e)
      exact .inr ⟨kept p ne,kept _ (by rw [Y.L.inv]; exact Ne.symm ne)⟩
    refine .inl ⟨not_ne_iff.mp ne,?_⟩
    by_cases off : T.away p
    · have eq : Y.L.wire p = X.L.wire p := wire.trans (ite_eq_left off)
      rw [eq,keep p off,keep _ ((T.away_wire p).mpr off)]
      exact not_ne_iff.mp (mt (fault p).mp ne)
    rw [show Y.L.wire p = p from wire.trans (ite_eq_right off)]
  have peak (v) : MaxWord (Y.S v) (Y.current v) (V v) := by
    rw [step.domain]
    exact ((step.fiber_at_insertion v).tight (alt.peak v)).1
  have off (p) (hp : p ∈ g) : V p.1 p.2 = false :=
    (keep p (T.untouched_away stay hp)).trans (alt.zero p hp)
  have single (j) (hj : j ∈ T.untouched) (ne : j ≠ g) : ∃! p, p ∈ j ∧ V p.1 p.2 = true := by
    have eq (p) (hp : p ∈ j) := keep p (T.untouched_away hj hp)
    obtain ⟨p,⟨hp,yes⟩,uniq⟩ := alt.single j (T.mem_untouched.mp hj).1 ne
    exact ⟨p,⟨hp,(eq p hp).trans yes⟩,fun q hq => uniq q ⟨hq.1,(eq q hq.1).symm.trans hq.2⟩⟩
  refine ⟨⟨step.old_group stay,peak,off,?_⟩,fixed⟩
  intro j hj ne
  rw [step.layout] at hj
  rcases (T.mem_next step.pos).mp hj with rfl | old
  · obtain ⟨p,hp,on⟩ := step.some_fresh alt stay matched
    exact ⟨p,⟨hp,on⟩,fun q hq => step.fresh_unique stay peak fixed off single q p hq.1 hp hq.2 on⟩
  exact single _ old ne

end Step

/-- A preliminary change of maximizing words and the contraction can
be treated as one operation. Only the target data are needed from the
preliminary change. -/
theorem Step.carry_protected {A c} {act : Active X.L X.S X.G X.p A c} {T : X.L.Round k}
    (step : (X.refresh act).Step T Y r) (old : X.Protected a bad g U)
    (stay : g ∈ T.untouched) (ready : Y.Ready (.inl r) step.fresh_bad)
    (same : X.SameTargets a bad Y (.inl r) step.fresh_bad) :
    Y.Protected (.inl r) step.fresh_bad g (T.project A U) := by
  have alt : (X.refresh act).Alternate g U := ⟨old.live,old.peak,old.zero,old.single⟩
  have target := ready.center_targets (step.fresh_mark step.root) (.inl rfl)
  obtain ⟨new,fixed⟩ := step.project_alternate alt stay
    (fun p => (old.targets p).trans ((same.target _).symm.trans (target p)))
    (fun p h => by
      have ht := (same.target _).mp ((target p).mpr h)
      exact (old.fixed p ht).trans (same.bits (.inl p) ht).symm)
  change Y.SameOrdinary (T.project A U) at fixed
  refine ⟨new,fun p => ?_,fun p hp => ?_⟩
  · rw [target]
    rcases fixed p with ⟨x,y⟩ | ⟨x,y⟩
    · simp [x,y]
    rw [x,y]
  exact ((fixed p).resolve_left (fun h => (target p).mp hp h.1)).1

namespace Protected
variable (old : X.Protected a bad g U)
include old

theorem motion_general {d : Port n m → ℝ} {t : ℝ} (seg : X.LiveSegment d t)
    (cap : ∀ p ∈ g, d p ≤ 1) (zero : ∀ p, (X.net a bad).Target (.inl p) → d p = 0)
    (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (X.refresh (seg.keep s hs hst)).Protected a bad g U ∧
      ∀ p ∈ g, d p = 1 ∧ X.along d s p = X.p p + s := by
  have fixed (p : Port n m) (h : U p.1 p.2 ≠ U (X.L.wire p).1 (X.L.wire p).2) : d p = 0 :=
    zero p ((old.targets p).mp h)
  refine ⟨⟨old.persists seg fixed cap s hs hst,old.targets,old.fixed⟩,fun p hp => ?_⟩
  have eq := le_antisymm (cap p hp) (old.speed seg.direction fixed hp)
  exact ⟨eq,by rw [along,eq,mul_one]⟩

theorem motion (Q : X.Quiet a bad) (E : Finset (Subtype (X.Asleep (X.net a bad).Input)))
    {t : ℝ} (seg : X.LiveSegment (Q.speed E) t)
    (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (X.refresh (seg.keep s hs hst)).Protected a bad g U ∧
      ∀ p ∈ g, Q.speed E p = 1 ∧ X.along (Q.speed E) s p = X.p p + s := by
  apply old.motion_general seg _ (fun p hp => Q.target_speed E (.inl p) hp) s hs hst
  intro p _
  rcases Q.speed_bound E p with e | e | e <;> rw [e] <;> norm_num

theorem no_vanishing {d : Port n m → ℝ} {t : ℝ} (dir : X.Direction d)
    (zero : ∀ p, (X.net a bad).Target (.inl p) → d p = 0) (p) (hp : p ∈ g)
    (ht : 0 < t) : 0 < X.along d t p :=
  old.protected_fee dir (fun q h => zero q ((old.targets q).mp h)) hp ht

end Protected
end TriangleFree.Search.Position
