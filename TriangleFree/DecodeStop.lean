-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchFee
public import TriangleFree.LiveTopHistory

@[expose] public section

/-!
Expose the beginning of the final segment. If it is not already a
paid position, an insertion has just occurred. Its new row gains a
strictly positive fee while some older row vanishes.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {T : Y.L.Round k} {r : Port n m}
    {a : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)}

theorem Step.funded_first (step : Y.Step T Z r) {d l} (seg : Z.LiveSegment d l) :
    0 < (Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.fee
      (T.newRow Y.B Y.A Y.c) := by
  have label : T.newRow Y.B Y.A Y.c = T.fresh.image Z.B.frame.lab := by rw [step.labels]; rfl
  have zero := step.prices.fresh _ step.root
  have up := seg.direction.start r ⟨_,step.fresh_group,step.root⟩ zero
  rw [label]
  refine lt_of_lt_of_eq ?_ ((Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.live _
    step.fresh_group _ step.root).symm
  change 0 < Z.p r + l * d r
  rw [zero,zero_add]
  exact mul_pos seg.positive up

theorem Stopped.last_split (stop : P.Stopped X a bad V) :
    ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l),
      V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
      (P.PaidPath Z ∨ ∃ (Y : Position W D K) (j : ℕ) (T : Y.L.Round j) (r : Port n m),
        P.PaidPath Y ∧ Y.Step T Z r ∧ 0 < V.payment.fee (T.newRow Y.B Y.A Y.c) ∧
          ∃ h ∈ Y.H, V.payment.fee h = 0) := by
  obtain ⟨expired,U,b,_,_,_,k,pending,_,walk,last⟩ := stop
  have ne : k ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := last
    omega
  have agree : V.ZeroAgreement :=
    fun _ hg _ hp zero => walk.agree_zero ne hg hp zero
  obtain ⟨g,hg,p,hp,hz⟩ := expired.zero
  have vanished : ∃ h ∈ V.H, V.payment.fee h = 0 :=
    ⟨_,V.B.frame.old _ hg,(V.payment.live g hg p hp).trans hz⟩
  cases walk with
  | start => contradiction
  | @extend Z i h l prev pos Q seg =>
    refine ⟨Z,_,l,seg,rfl,agree,?_⟩
    by_cases ok : Z.Positive
    · exact .inl (pending.finish prev.trace ok)
    obtain rfl := prev.trace.zero (not_ne_iff.mp (mt pos ok))
    obtain ⟨Y,j,T,r,old,step,_⟩ := pending.resolve_left (fun h => ok h.positive)
    have funded := step.funded_first seg
    obtain ⟨w,hw,eq⟩ := vanished
    refine .inr ⟨Y,j,T,r,old,step,funded,w,?_,eq⟩
    change w ∈ Z.H at hw
    rw [step.row] at hw
    exact (Finset.mem_insert.mp hw).resolve_left (fun e => funded.ne' (e ▸ eq))

end TriangleFree.Search.Position
