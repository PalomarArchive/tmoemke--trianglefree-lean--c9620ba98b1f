-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchRelease

@[expose] public section

/-!
Select the last price segment and the protected assignments at its
start together. An assignment outside the reserve still maximizes
at the endpoint, even if some other charges vanish there.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X V : Position W D K} {R : Family n m} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)}

theorem Stopped.protect_split (stop : X.Stopped X a bad V) (pool : X.Reserve a bad R) :
    ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l)
      (b : Port n m ⊕ Port n m) (h : Z.bits b ≠ Z.bits (Z.L.mate b)),
      V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
      X.SameTargets a bad Z b h ∧
      (X.PaidPath Z ∨ ∃ (Y : Position W D K) (j : ℕ) (T : Y.L.Round j) (r : Port n m),
        X.PaidPath Y ∧ Y.Step T Z r ∧ 0 < V.payment.fee (T.newRow Y.B Y.A Y.c) ∧
          ∃ w ∈ Y.H, V.payment.fee w = 0) ∧
      ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
        ∃ U, Z.Protected b h g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v) := by
  obtain ⟨expired,B,b,_,_,_,k,pending,path,walk,last⟩ := stop
  have ne : k ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := last
    omega
  have agree : V.ZeroAgreement := fun _ hg _ hp zero => walk.agree_zero ne hg hp zero
  obtain ⟨g,hg,p,hp,hz⟩ := expired.zero
  have vanished : ∃ w ∈ V.H, V.payment.fee w = 0 :=
    ⟨_,V.B.frame.old _ hg,(V.payment.live g hg p hp).trans hz⟩
  cases walk with
  | start => contradiction
  | @extend Z i h l prev pos Q seg =>
    refine ⟨Z,_,l,seg,b,h,rfl,agree,path.fixed.trans (prev.trace.fixed h),?_,?_⟩
    · by_cases ok : Z.Positive
      · exact .inl (pending.finish prev.trace ok)
      obtain rfl := prev.trace.zero (not_ne_iff.mp (mt pos ok))
      obtain ⟨Y,j,T,r,old,step,_⟩ := pending.resolve_left (fun h => ok h.positive)
      have funded := step.funded_first seg
      obtain ⟨w,hw,eq⟩ := vanished
      refine .inr ⟨Y,j,T,r,old,step,funded,w,?_,eq⟩
      change w ∈ Z.H at hw
      rw [step.row] at hw
      exact (Finset.mem_insert.mp hw).resolve_left (fun e => funded.ne' (e ▸ eq))
    intro j hj out
    obtain ⟨U,alt⟩ := (prev.reserve (path.reserve pool) h j hj).resolve_left out
    exact ⟨U,alt,(alt.motion Q Q.down seg l seg.positive.le le_rfl).1.peak⟩

theorem Stopped.protect_last (stop : X.Stopped X a bad V) (pool : X.Reserve a bad R) :
    ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l)
      (b : Port n m ⊕ Port n m) (h : Z.bits b ≠ Z.bits (Z.L.mate b)),
      V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
      X.SameTargets a bad Z b h ∧
      ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ∉ R →
        ∃ U, Z.Protected b h g U ∧ ∀ v, MaxWord (V.S v) (V.current v) (U v) := by
  obtain ⟨Z,d,l,seg,b,h,eq,agree,same,_,keep⟩ := stop.protect_split pool
  exact ⟨Z,d,l,seg,b,h,eq,agree,same,keep⟩

end TriangleFree.Search.Position
