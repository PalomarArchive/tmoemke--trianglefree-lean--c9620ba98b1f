-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBatchTransport
public import TriangleFree.CertBatchState

@[expose] public section

/-!
For each protected row remaining active after an expiry, construct a
separate protected alternate at the restarted root. No agreement between
the choices for different rows is needed.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey)

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Z V : Position W D K} {Y : Cut W D K} {g : Finset (Port n m)}
    {U : Assignment n m} {π : Fin n → Finset (GateKey m)}
    {a b : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)}
    {hz : Z.bits b ≠ Z.bits (Z.L.mate b)}
    {d : Port n m → ℝ} {l : ℝ} {R : Family n m}

theorem GateStack.transport (path : Y.GateStack π Z.cut)
    (seg : Z.LiveSegment d l) (endpt : V = Z.refresh (seg.keep l seg.positive.le le_rfl))
    (funds : Z.FundedRows) (zero : ∀ h ∈ Z.H, h ∉ Y.H → V.payment.fee h = 0)
    (ex : ∀ v, Z.cut.GateExposure v (π v))
    (same : X.SameTargets a bad Z b hz)
    (st : Y.BatchState Z V)
    (alt : Z.Protected b hz g U)
    (last : ∀ v, MaxWord (V.S v) (V.current v) (U v))
    (old : g.image Z.B.frame.lab ∈ Y.H) (z)
    (h : (Y.realize st.now).bits z ≠ (Y.realize st.now).bits ((Y.realize st.now).L.mate z))
    (next : X.SameTargets a bad (Y.realize st.now) z h) :
    ∃ B, (Y.realize st.now).Protected z h g B := by
  subst V
  obtain ⟨B,other⟩ := path.other alt.toAlternate funds old (seg.keep l seg.positive.le le_rfl) zero ex
  have peak := seg.keep_other (U := U) last other.top other.before
  rw [← st.scores] at peak
  have fixed (p) : ((Y.realize st.now).net z h).Target p ↔ (Z.net b hz).Target p :=
    (next.target p).trans (same.target p).symm
  refine ⟨Y.B.project B,⟨(path.keep_label alt.live old).1,fun v => ?_,other.off,other.single⟩,
    fun p => (other.ordinary p).trans ((alt.targets p).trans (fixed _).symm),fun p hp => ?_⟩
  · have top := (((Y.realize st.now).payment.fiber v).tight (peak v)).1
    rw [← (Y.realize st.now).B.dom] at top
    exact top
  have oldTarget := (fixed _).mp hp
  have orig := (same.target _).mp oldTarget
  exact (other.fixed _ ((alt.targets _).mpr oldTarget)).trans ((alt.fixed _ oldTarget).trans
    ((same.bits _ orig).trans (next.bits _ orig).symm))

theorem GateStack.carry (path : Y.GateStack π Z.cut)
    (seg : Z.LiveSegment d l) (endpt : V = Z.refresh (seg.keep l seg.positive.le le_rfl))
    (funds : Z.FundedRows) (zero : ∀ h ∈ Z.H, h ∉ Y.H → V.payment.fee h = 0)
    (ex : ∀ v, Z.cut.GateExposure v (π v))
    (same : X.SameTargets a bad Z b hz)
    (st : Y.BatchState Z V) (limit : Y.AbsorbsOnly π Z.cut R)
    (keep : ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
      ∃ U, Z.Protected b hz g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v))
    (z) (h : (Y.realize st.now).bits z ≠ (Y.realize st.now).bits ((Y.realize st.now).L.mate z))
    (next : X.SameTargets a bad (Y.realize st.now) z h) :
    (Y.realize st.now).Reserve z h R := by
  intro j hj
  change j ∈ Y.L.groups at hj
  by_cases mem : j.image Y.B.frame.lab ∈ R
  · exact .inl mem
  obtain ⟨live,labels⟩ := path.retain_label limit hj mem
  change j.image Y.B.frame.lab = j.image Z.B.frame.lab at labels
  obtain ⟨U,alt,last⟩ := keep j live (by rw [← labels]; exact mem)
  exact .inr (path.transport seg endpt funds zero ex same st alt last
    (by rw [← labels]; exact Y.B.frame.old j hj) z h next)

end TriangleFree.Search.Cut
