-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverGate
public import TriangleFree.LiveRecoverMarks
public import TriangleFree.LiveRecoverMove

@[expose] public section

/-!
Preserve the exposed layer through later prices, switches and rounds
that miss its gate. The common zero witness for a segment is used
only at a single mark at a time.
-/
namespace TriangleFree.Search.Position.GateLayer
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z U V : Position W D K} {v : Fin n} {q : Port n m → ℝ}
    {T : X.L.Round k} {r : Port n m}
    (lay : X.GateLayer T Y V v q) (step : X.Step T Y r)
include lay

theorem insert {R : V.L.Round j} {a : Port n m}
    (next : V.Step R Z a) (none : ∀ i, R.away (v,i)) :
    X.GateLayer T Y Z v q := by
  obtain ⟨g,hg,marked⟩ := lay.marks
  obtain ⟨h,hh,keep⟩ := next.gate_marks none hg
  exact ⟨(next.gate_map none).trans lay.same,by rw [next.same_score]; exact lay.fiber,
    ⟨h,hh,fun s hs => (keep _ (marked s hs)).1⟩,fun s hs =>
      ⟨(lay.paid s hs).1,(keep _ (marked s hs)).2.trans (lay.paid s hs).2⟩,
    lay.equal,lay.refs⟩

theorem switch {A c} (act : Active V.L V.S V.G V.p A c) :
    X.GateLayer T Y (V.refresh act) v q :=
  ⟨lay.same,lay.fiber,lay.marks,lay.paid,lay.equal,lay.refs⟩

include step

theorem move {d t} (seg : V.LiveSegment d t)
    (pos : (V.refresh (seg.keep t seg.positive.le le_rfl)).Positive) :
    X.GateLayer T Y (V.refresh (seg.keep t seg.positive.le le_rfl)) v
      (q - V.p + V.along d t) := by
  let act := seg.keep t seg.positive.le le_rfl
  have fiber := step.gate_fiber act lay.same lay.fiber
  obtain ⟨g,hg,marked⟩ := lay.marks
  refine ⟨lay.same,fiber,lay.marks,?_,?_,?_⟩
  · intro s hs
    have le : V.along d t (v,s.i) ≤ (q - V.p + V.along d t) (v,s.i) :=
      le_add_of_nonneg_left (sub_nonneg.mpr (lay.paid s hs).2)
    exact ⟨(pos _ ⟨_,hg,marked s hs⟩).trans_le le,le⟩
  · intro s hs u hu
    have a := (V.L.legal_iff.mp V.now.funds.legal).1 _ hg _ (marked s hs) _ (marked u hu)
    have b := (V.L.legal_iff.mp act.funds.legal).1 _ hg _ (marked s hs) _ (marked u hu)
    simp only [Pi.add_apply,Pi.sub_apply,lay.equal _ hs _ hu,a,b]
  intro s hs
  obtain ⟨B,hB,off,keep⟩ := seg.common (v,s.i) ⟨_,hg,marked s hs⟩
  have top := lay.old_top hB
  have zero : T.proj X.A v (X.B.f v B) s.i = false := by
    change V.B.f v B s.i = false at off
    rw [lay.same,step.sites] at off
    exact off
  have turn := lay.turn step hs top zero
  have late := (fiber.tight (keep t seg.positive.le le_rfl)).1
  rw [← X.B.dom] at late
  exact ⟨_,late,zero,(step.carry_turn hs top turn (step.layer_top late)).2⟩

theorem trace (tr : V.Trace U i) (pos : i ≠ 0 → U.Positive) :
    ∃ b, X.GateLayer T Y U v b := by
  induction tr with
  | start => exact ⟨q,lay⟩
  | extend _ prev seg ih =>
    obtain ⟨b,hb⟩ := ih prev
    exact ⟨_,hb.move step seg (pos (Nat.succ_ne_zero _))⟩

end TriangleFree.Search.Position.GateLayer
