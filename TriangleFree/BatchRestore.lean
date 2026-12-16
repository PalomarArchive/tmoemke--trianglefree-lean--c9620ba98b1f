-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchReorder

@[expose] public section

/-!
A static cut supplies an actual opening including all protected
assignments. The reserve only has to be downward closed on the rows
that occur. Every phase starts with this property, and intersection
with the remaining family preserves it.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m i k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P Z V : Position W D K} {R : Family n m} {J : Fin n → List (ParitySite m)}
    {a b : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)}
    {hz : Z.bits b ≠ Z.bits (Z.L.mate b)} {d : Port n m → ℝ} {l : ℝ}

theorem Stopped.vanished_in (stop : X.Stopped X a bad V) (pool : X.Reserve a bad R)
    (funds : Z.FundedRows) {q} (act : Active Z.L Z.S Z.G q Z.A Z.c)
    (endpt : V = Z.refresh act) (h) (mem : h ∈ Z.H) (zero : V.payment.fee h = 0) :
    h ∈ R := by
  subst V
  by_cases live : ∃ g ∈ Z.L.groups, g.image Z.B.frame.lab = h
  · obtain ⟨g,hg,rfl⟩ := live
    obtain ⟨p,hp⟩ := Z.L.present _ hg
    exact stop.reserve_zero pool g hg p hp
      (((Z.refresh act).payment.live g hg p hp).symm.trans zero)
  have off : ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ≠ h := fun g hg e => live ⟨_,hg,e⟩
  exact ((funds h mem).ne' ((Z.payment.fixed _ mem off).trans
    (((Z.refresh act).payment.fixed _ mem off).symm.trans zero))).elim

theorem SortedCut.opening (cut : P.SortedCut Z J V)
    (valid : P.Recorded X R) (pool : X.Reserve a bad R) (run : X.LiveRun a bad V i k)
    (stop : X.Stopped X a bad V) (seg : Z.LiveSegment d l)
    (endpt : V = Z.refresh (seg.keep l seg.positive.le le_rfl))
    (agree : V.ZeroAgreement) (same : X.SameTargets a bad Z b hz)
    (pos : Z.Positive) (funds : Z.FundedRows) (replay : P.Replay Z J)
    (keep : ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
      ∃ U, Z.Protected b hz g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v)) :
    ∃ U, X.Opening a bad R V U ∧ P.Recorded U (R ∩ U.H) ∧ U.paid = V.paid := by
  obtain ⟨Y,L,hist,path,ret,early,late⟩ := cut
  have low := valid.2.2.1.extend run.stack.universal valid.2.1
  subst V
  have before : Lower R Z := low
  have gone := fun h hh out => stop.vanished_in pool funds (seg.keep l seg.positive.le le_rfl)
    rfl h hh (late h hh out)
  have ex := replay.track.exposure pos
  obtain ⟨st⟩ := path.batch seg funds agree late ex
  have first := st.positive early
  have endpoint := replay.track.along seg l seg.positive.le le_rfl
  have next := Replay.reset endpoint (.move hist st.now) ret st.scores first
  refine ⟨Y.refresh st.now,⟨first,next.track.witnesses,st.faults,st.cap,?_,
    path.carry seg rfl funds late ex same st (.of_lower before gone) keep⟩,
    ⟨st.funded early,Finset.inter_subset_right,before.inter path.subset,L,next⟩,st.scores⟩
  intro g hg p hp zero mem
  exact (early _ mem).ne' (((Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.live
    g hg p hp).trans zero)

end TriangleFree.Search.Position
