-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalReplay
public import TriangleFree.BatchProtect
public import TriangleFree.BatchInterior

@[expose] public section

/-!
Select a positive cut before the final price event. A fresh insertion
can be followed to an interior point without another search event.
All the alternatives protected at the start still maximize at this
cut, which retains the replay needed for subsequent local resets.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Z P V : Position W D K} {R : Family n m} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {L : Fin n → List (ParitySite m)}

theorem Replay.middle (hist : P.Replay Z L) {d l} (seg : Z.LiveSegment d l) :
    P.Replay seg.middle L :=
  ⟨.move hist.static seg.midAct,
    (hist.track.along seg _ (half_pos seg.positive).le
      (half_lt_self seg.positive).le).positive seg.middle_positive⟩

theorem Stopped.replay_mid (stop : X.Stopped X a bad V) (pool : X.Reserve a bad R)
    (funds : X.FundedRows) (hist : P.Replay X L) :
    ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l)
      (b : Port n m ⊕ Port n m) (h : Z.bits b ≠ Z.bits (Z.L.mate b)),
      V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
      X.SameTargets a bad Z b h ∧ Z.Positive ∧ Z.FundedRows ∧ (∃ J, P.Replay Z J) ∧
      ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
        ∃ U, Z.Protected b h g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v) := by
  obtain ⟨Z,d,l,seg,b,h,rfl,agree,same,path,keep⟩ := stop.protect_split pool
  rcases path with paid | ⟨Y,j,T,r,paid,step,_,_⟩
  · obtain ⟨J,atZ,_⟩ := hist.follow paid
    exact ⟨Z,d,l,seg,b,h,rfl,agree,same,paid.positive,paid.funded_from funds,⟨J,atZ⟩,keep⟩
  obtain ⟨J,atY,_⟩ := hist.follow paid
  have fixed : X.SameTargets a bad seg.middle b h :=
    ⟨same.target,same.bits,same.mates⟩
  refine ⟨seg.middle,d,l/2,seg.tail,b,h,seg.middle_endpoint,agree,fixed,seg.middle_positive,
    seg.middle_funded step (paid.funded_from funds),
    ⟨_,(atY.push paid.positive step).middle seg⟩,?_⟩
  intro g hg out
  obtain ⟨U,alt,last⟩ := keep _ hg out
  exact ⟨U,⟨⟨alt.live,seg.middle_peak U alt.peak last,alt.zero,alt.single⟩,
    alt.targets,alt.fixed⟩,last⟩

end TriangleFree.Search.Position
