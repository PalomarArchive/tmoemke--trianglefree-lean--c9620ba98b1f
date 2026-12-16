-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveUndoLift
public import TriangleFree.LiveUndoBound

@[expose] public section

/-!
Expansion of the most recent contraction at an actual zero event.
The words to be lifted need only be maximizing during the last open
segment and agree on the disappearing group. They may disagree at
other centers and they need not be the current words of the search.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {q d : Port n m → ℝ} {A U : Assignment n m} {c f : Port n m → Bool} {t : ℝ}
    (path : Y.LayerPath q) (act : Active Y.L Y.S Y.G q A c)
    (can : (Y.refresh act).Positive ∨ (q = Y.p ∧ A = Y.A))
    (seg : (Y.refresh act).LiveSegment d t)
    (zero : (Y.refresh act).along d t r = 0)

include step path can seg zero

/-- All eligible assignments lift independently through this event. -/
theorem reopen_at (u : ℝ) (hu : 0 < u) (hut : u < t)
    (post : Active Y.L Y.S Y.G ((Y.refresh act).along d u) U f)
    (single : ∃! p, p ∈ T.fresh ∧ U p.1 p.2 = true) :
    ∃ B g, ∃ old : Active X.L X.S X.G (X.p - Y.p + (Y.refresh act).along d t) B g,
      Reopened (X := X) T Y U f B g ∧
      (X.refresh old).Witnessed ∧
      (X.refresh old).paid = ((Y.refresh act).refresh (seg.keep t seg.positive.le le_rfl)).paid ∧
      (X.refresh old).value = (Y.refresh act).value - t ∧
      (∀ a ∈ X.H, (X.refresh old).payment.fee a =
        ((Y.refresh act).refresh (seg.keep t seg.positive.le le_rfl)).payment.fee a) := by
  let Z := Y.refresh act
  have refs := step.references_path (.move path act can seg u hu.le hut.le)
  have pos : 0 < Z.along d u r :=
    seg.interior u hu hut r ⟨_,step.fresh_group,step.root⟩
  obtain ⟨B,g,restore,peak⟩ := step.layer_reopen post refs pos post.peak single
  have last : Active Y.L Y.S Y.G (Z.along d t) A c := seg.keep t seg.positive.le le_rfl
  have late (v) : MaxWord (Y.S v) (shift Y.G (Z.along d t) v) (T.proj X.A v (B v)) := by
    have e : T.proj X.A v (B v) = U v := congrFun restore.projected v
    rw [e]
    obtain ⟨initial,eq⟩ := (seg.interval v _ u hu hut).mp (post.peak v)
    have tight := (seg.keep t seg.positive.le le_rfl).peak v
    rw [Z.along_current] at tight
    change MaxWord (Z.S v) (shift Z.G (Z.along d t) v) (U v)
    rw [Z.along_current]
    exact neutral_tight (Z.now.peak v) initial eq tight
  have old : Active X.L X.S X.G (X.p - Y.p + Z.along d t) B g := by
    refine ⟨step.reopen_funds last.funds zero,fun v => ?_,restore.single⟩
    rw [← step.reopen_score last.funds zero]
    exact step.layer_carry (peak v) (late v)
  have full : Y.LayerPath (Z.along d t) := .move path act can seg t seg.positive.le le_rfl
  exact ⟨B,g,old,restore,step.reopen_witnessed full last
    (seg.witnessed t seg.positive.le le_rfl) zero old,step.reopen_paid last zero old,
    (step.reopen_value last zero old).trans (seg.descent t seg.positive.le le_rfl),
    step.reopen_fees last zero old⟩

/-- The current assignment needs no choice of an interior point. -/
theorem reopen_current (agree : ∀ a ∈ T.fresh, A a.1 a.2 = c a) :
    ∃ B g, ∃ old : Active X.L X.S X.G (X.p - Y.p + (Y.refresh act).along d t) B g,
      Reopened (X := X) T Y A c B g ∧
      (X.refresh old).Witnessed ∧
      (X.refresh old).paid = ((Y.refresh act).refresh (seg.keep t seg.positive.le le_rfl)).paid ∧
      (X.refresh old).value = (Y.refresh act).value - t ∧
      (∀ a ∈ X.H, (X.refresh old).payment.fee a =
        ((Y.refresh act).refresh (seg.keep t seg.positive.le le_rfl)).payment.fee a) := by
  have pos : 0 < t / 2 := half_pos seg.positive
  have lt : t / 2 < t := half_lt_self seg.positive
  refine step.reopen_at path act can seg zero _ pos lt (seg.keep _ pos.le lt.le) ?_
  obtain ⟨p,⟨hp,on⟩,uniq⟩ := act.single _ step.fresh_group
  exact ⟨p,⟨hp,(agree _ hp).trans on⟩,fun a h => uniq a ⟨h.1,(agree _ h.1).symm.trans h.2⟩⟩

end TriangleFree.Search.Position.Step
