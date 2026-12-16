-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertByOrder
public import TriangleFree.BatchInterior

@[expose] public section

/-!
Maintain an ordered certified history along the entire paid path.
The predicate on orders is fixed during each segment since it uses
only the gate forest and the stored data. A reference at an interior
point therefore suffices to change the order at a crossing.
-/
namespace TriangleFree.Search.Position.Ordered
open TriangleFree.Dual HeightOrder

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y : Position W D K} {d : Port n m → ℝ} {l : ℝ}
    (ties : ∀ (X : Position W D K) (f : Fin n → GateTrack m) (R : List (Row n m)),
      X.PriceEndpoint f → PositiveBlocks X.rowHeight (P.ByOrder X f) R)

include ties

theorem split_at (h : P.Ordered X) (funds : X.HeightStart) (seg : X.LiveSegment d l)
    (u : ℝ) (hu : 0 ≤ u) (ul : u ≤ l) :
    ∃ f R S, X.PriceTracked f ∧ P.ByOrder X f (R ++ S) ∧
      Desc (X.refresh (seg.keep u hu ul)).rowHeight (R ++ S) ∧
      (∀ a ∈ R, 0 < (X.refresh (seg.keep u hu ul)).payment.fee a) ∧
      (∀ a ∈ S, (X.refresh (seg.keep u hu ul)).payment.fee a = 0) := by
  obtain ⟨f,L,track,hist,sorted⟩ := h
  have blocks (t : ℝ) (ht : 0 ≤ t) (lt : t < l) :
      PositiveBlocks (X.refresh (seg.keep t ht lt.le)).rowHeight (P.ByOrder X f) L := by
    have eq : P.ByOrder (X.refresh (seg.keep t ht lt.le)) f = P.ByOrder X f :=
      funext fun _ => propext (ByOrder.refresh_iff _)
    rw [← eq]
    exact ties _ _ _ (track.along seg t ht lt.le)
  obtain ⟨R,S,_,order,rep,up,low⟩ := seg.height_cut_at u hu ul funds hist.mem sorted hist blocks
  exact ⟨f,R,S,track,rep,order,up,low⟩

theorem split (h : P.Ordered X) (funds : X.FundedRows) (seg : X.LiveSegment d l) :
    ∃ f R S, X.PriceTracked f ∧ P.ByOrder X f (R ++ S) ∧
      Desc (X.refresh (seg.keep l seg.positive.le le_rfl)).rowHeight (R ++ S) ∧
      (∀ a ∈ R, 0 < (X.refresh (seg.keep l seg.positive.le le_rfl)).payment.fee a) ∧
      (∀ a ∈ S, (X.refresh (seg.keep l seg.positive.le le_rfl)).payment.fee a = 0) :=
  h.split_at ties funds.heightStart seg l seg.positive.le le_rfl

theorem advance (h : P.Ordered X) (funds : X.HeightStart) (seg : X.LiveSegment d l)
    (u : ℝ) (hu : 0 ≤ u) (ul : u ≤ l) (pos : (X.refresh (seg.keep u hu ul)).Positive) :
    P.Ordered (X.refresh (seg.keep u hu ul)) := by
  obtain ⟨f,R,S,track,rep,sorted,_⟩ := h.split_at ties funds seg u hu ul
  exact ⟨f,R ++ S,(track.along seg u hu ul).positive pos,rep.refresh _,sorted⟩

theorem middle (h : P.Ordered X) (funds : X.HeightStart) (seg : X.LiveSegment d l) :
    P.Ordered seg.middle :=
  h.advance ties funds seg _ (half_pos seg.positive).le
    (half_lt_self seg.positive).le seg.middle_positive

theorem move (h : P.Ordered X) (funds : X.HeightStart) (tr : X.Trace Y k) (pos : Y.Positive) :
    P.Ordered Y := by
  induction tr with
  | start => exact h
  | @extend Z i d l prev positive seg ih =>
    have before : P.Ordered Z ∧ Z.HeightStart := by
      by_cases empty : i = 0
      · rw [prev.zero empty]
        exact ⟨h,funds⟩
      refine ⟨ih (positive empty),?_⟩
      obtain ⟨_,act,rfl⟩ := prev.as_refresh
      exact (funds.funded act (positive empty)).heightStart
    exact before.1.advance ties before.2 seg l seg.positive.le le_rfl pos

theorem follow (h : P.Ordered X) (funds : X.FundedRows) (path : X.PaidPath Y) :
    P.Ordered Y := by
  induction path with
  | start => exact h
  | switch prev act ih => exact ih.switch prev.positive act
  | move prev tr pos ih => exact ih.move ties (prev.funded_from funds).heightStart tr pos
  | insert prev step tr pos ih =>
    exact (ih.push prev.positive step).move ties (step.heightStart (prev.funded_from funds)) tr pos

end TriangleFree.Search.Position.Ordered
