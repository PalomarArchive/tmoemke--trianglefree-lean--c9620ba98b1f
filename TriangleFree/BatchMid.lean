-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchProtect
public import TriangleFree.BatchHistory
public import TriangleFree.BatchInterior

@[expose] public section

/-!
For a stopped search, start the final segment at a positive
position with every row paid. If the previous contraction has just
occurred, move into the segment first. Protected alternatives maximize
at both ends, hence also at this new start.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {R : Family n m} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {h : Z.bits b ≠ Z.bits (Z.L.mate b)}
    {s : Fin n → GateTrack m} {T : Y.L.Round k} {r : Port n m}
    {d : Port n m → ℝ} {l : ℝ} {g : Finset (Port n m)} {U : Assignment n m}

theorem Ledger.middle (hist : P.Ledger Y s) (pos : Y.Positive)
    (step : Y.Step T Z r) (seg : Z.LiveSegment d l) :
    ∃ t, P.Ledger seg.middle t := by
  let t (v) := (s v).across (Y.B.f v) (T.sites Y.A v)
  have incl (v) : (s v).keys ⊆ (t v).keys := fun _ h => (step.keys_add _ _ _).mpr (.inl h)
  have part : Y.GateStack (fun v => (t v).keys) Z :=
    .push .start step (fun v p hp => (step.keys_add _ _ _).mpr (.inr ⟨p,hp,rfl⟩))
  exact ⟨t,.next hist (.move part seg.midAct) ((step.continues pos).trans seg.middle_continues)
    (seg.middle_track (hist.track.step pos step)) incl (.inr ⟨_,step.row⟩)⟩

theorem Stopped.protect_mid (stop : X.Stopped X a bad V) (pool : X.Reserve a bad R)
    (funds : X.FundedRows) (hist : P.Ledger X s) :
    ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l)
      (b : Port n m ⊕ Port n m) (h : Z.bits b ≠ Z.bits (Z.L.mate b)),
      V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
      X.SameTargets a bad Z b h ∧ Z.Positive ∧ Z.FundedRows ∧ (∃ t, P.Ledger Z t) ∧
      ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
        ∃ U, Z.Protected b h g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v) := by
  obtain ⟨Z,d,l,seg,b,h,rfl,agree,same,route,keep⟩ := stop.protect_split pool
  rcases route with paid | ⟨Y,j,T,r,paid,step,_,_⟩
  · exact ⟨Z,d,l,seg,b,h,rfl,agree,same,paid.positive,paid.funded_from funds,
      hist.follow paid,keep⟩
  obtain ⟨u,prev⟩ := hist.follow paid
  have link : X.SameTargets a bad seg.middle b h := ⟨same.target,same.bits,same.mates⟩
  refine ⟨seg.middle,d,l/2,seg.tail,b,h,seg.middle_endpoint,agree,link,seg.middle_positive,
    seg.middle_funded step (paid.funded_from funds),prev.middle paid.positive step seg,?_⟩
  intro g hg out
  obtain ⟨U,alt,last⟩ := keep g hg out
  exact ⟨U,⟨⟨alt.live,seg.middle_peak U alt.peak last,alt.zero,alt.single⟩,
    alt.targets,alt.fixed⟩,last⟩

end TriangleFree.Search.Position
