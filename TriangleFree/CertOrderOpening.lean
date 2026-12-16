-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertReady

@[expose] public section

/-!
A certified split at the last price event provides an actual opening.
Only the prefix remains in the new history. The suffix is reversed
once for the current assignment and separately for each protected
alternate. Neither the order at insertion nor the choices of the
other alternates constrain these reversals.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual HeightOrder

variable {n m i k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X P Z V : Position W D K} {R : Family n m} {f : Fin n → GateTrack m}
    {B C : List (Row n m)}
    {a b : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)}
    {hz : Z.bits b ≠ Z.bits (Z.L.mate b)} {d : Port n m → ℝ} {l : ℝ}

theorem ByOrder.opening (order : P.ByOrder Z f (B ++ C))
    (valid : P.ReadyOrder X R) (pool : X.Reserve a bad R) (run : X.LiveRun a bad V i k)
    (stop : X.Stopped X a bad V) (seg : Z.LiveSegment d l)
    (endpt : V = Z.refresh (seg.keep l seg.positive.le le_rfl))
    (agree : V.ZeroAgreement) (same : X.SameTargets a bad Z b hz)
    (pos : Z.Positive) (funds : Z.FundedRows) (track : Z.PriceTracked f)
    (sorted : Desc V.rowHeight (B ++ C))
    (up : ∀ a ∈ B, 0 < V.payment.fee a) (down : ∀ a ∈ C, V.payment.fee a = 0)
    (keep : ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
      ∃ U, Z.Protected b hz g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v)) :
    ∃ U, X.Opening a bad R V U ∧ P.ReadyOrder U (R ∩ U.H) := by
  obtain ⟨L,hist,rfl⟩ := order
  obtain ⟨Y,J,F,pre,post,rfl⟩ := hist.split
  have path := pre.append_gates post
  have early (a) (ha : a ∈ Y.H) : 0 < V.payment.fee a := by
    rw [← pre.rows] at ha
    exact up a (List.mem_toFinset.mp ha)
  have late (a) (ha : a ∈ Z.H) (out : a ∉ Y.H) : V.payment.fee a = 0 := by
    change a ∈ Z.cut.H at ha
    rw [post.rows] at ha
    exact down a (List.mem_toFinset.mp ((Finset.mem_union.mp ha).resolve_left out))
  have low := valid.2.2.1.extend run.stack.universal valid.2.1
  subst V
  have before : Lower R Z := low
  have gone := fun h hh out => stop.vanished_in pool funds (seg.keep l seg.positive.le le_rfl)
    rfl h hh (late h hh out)
  have ex := track.exposure pos
  obtain ⟨st⟩ := path.batch seg funds agree late ex
  have first := st.positive early
  have restored : P.cut.Chronicle (Y.realize st.now).cut J B :=
    .move pre (q := st.q) (A := st.A) (c := st.c) ⟨st.now.funds⟩
  have endpoint := track.along seg l seg.positive.le le_rfl
  have next := restored.projection.reset endpoint
    (fun v => GateTrack.Retains.suffix (J v) (F v)) st.scores first
  have ordered : P.Ordered (Y.realize st.now) := by
    refine ⟨forestAt J,B,next,⟨J,restored,rfl⟩,?_⟩
    rw [st.heights path.subset late]
    exact (List.pairwise_append.mp sorted).1
  refine ⟨Y.realize st.now,⟨first,next.witnesses,st.faults,st.cap,?_,
    path.carry seg rfl funds late ex same st (.of_lower before gone) keep⟩,
    st.funded early,Finset.inter_subset_right,before.inter path.subset,ordered⟩
  intro g hg p hp zero mem
  exact (early _ mem).ne' (((Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.live
    g hg p hp).trans zero)

end TriangleFree.Search.Position
