-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertOrdered
public import TriangleFree.BatchProtect

@[expose] public section

/-!
Select a positive position before the last vanishing event while
retaining the ordered history and the protected maximizing words.
When insertion was the last structural change, use the midpoint
of the very first segment following it.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual HeightOrder

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X P V : Position W D K} {R : Family n m} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)}

theorem Stopped.ordered_mid
    (ties : ∀ (X : Position W D K) (f : Fin n → GateTrack m) (R : List (Row n m)),
      X.PriceEndpoint f → PositiveBlocks X.rowHeight (P.ByOrder X f) R)
    (stop : X.Stopped X a bad V) (pool : X.Reserve a bad R)
    (funds : X.FundedRows) (hist : P.Ordered X) :
    ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l)
      (b : Port n m ⊕ Port n m) (h : Z.bits b ≠ Z.bits (Z.L.mate b)),
      V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
      X.SameTargets a bad Z b h ∧ Z.Positive ∧ Z.FundedRows ∧ P.Ordered Z ∧
      ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
        ∃ U, Z.Protected b h g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v) := by
  obtain ⟨Z,d,l,seg,b,h,rfl,agree,same,path,keep⟩ := stop.protect_split pool
  rcases path with paid | ⟨Y,j,T,r,paid,step,_,_⟩
  · exact ⟨Z,d,l,seg,b,h,rfl,agree,same,paid.positive,paid.funded_from funds,
      hist.follow ties funds paid,keep⟩
  have atY := hist.follow ties funds paid
  have fixed : X.SameTargets a bad seg.middle b h :=
    ⟨same.target,same.bits,same.mates⟩
  have pre := paid.funded_from funds
  refine ⟨seg.middle,d,l/2,seg.tail,b,h,seg.middle_endpoint,agree,fixed,seg.middle_positive,
    seg.middle_funded step pre,
    (atY.push paid.positive step).middle ties (step.heightStart pre) seg,?_⟩
  intro g hg out
  obtain ⟨U,alt,last⟩ := keep _ hg out
  exact ⟨U,⟨⟨alt.live,seg.middle_peak U alt.peak last,alt.zero,alt.single⟩,
    alt.targets,alt.fixed⟩,last⟩

end TriangleFree.Search.Position
