-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchCut
public import TriangleFree.BatchEnd
public import TriangleFree.BatchStack
public import TriangleFree.DecodePaid
public import TriangleFree.DecodeStop

@[expose] public section

/-!
The precise remaining obstruction to the prefix rule. An earlier
charge vanishes and a later one is positive at the very same event.
If this never occurs, arbitrary simultaneous expirations can be
handled without commuting any rounds.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {s t : Fin n → GateTrack m}
    {a : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)}

def PrefixOpening (P X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (V : Position W D K) :=
  ∃ U t, X.Opening a bad X.H V U ∧ P.Ledger U t ∧ U.FundedRows ∧ U.H ⊆ X.H ∧ U.paid = V.paid

def Crossing (P X V : Position W D K) :=
  ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l)
    (t : Fin n → GateTrack m), V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧
    V.ZeroAgreement ∧ Z.Tracked t ∧ X.GateStack (fun v => (t v).keys) Z ∧
    P.Inverted (fun v => (t v).keys) Z V

theorem Ledger.reopen (hist : P.Ledger X s) (funds : X.FundedRows)
    (path : X.PaidPath Z) {d l} (seg : Z.LiveSegment d l)
    (agree : V.ZeroAgreement) (endpt : V = Z.refresh (seg.keep l seg.positive.le le_rfl))
    (old : ∃ h ∈ X.H, V.payment.fee h = 0)
    (a) (bad : X.bits a ≠ X.bits (X.L.mate a)) :
    PrefixOpening P X a bad V ∨ Crossing P X V := by
  subst V
  let V := Z.refresh (seg.keep l seg.positive.le le_rfl)
  obtain ⟨u,tail,track,incl⟩ := path.extend_track hist.track
  have nn : ∀ a ∈ Z.H, 0 ≤ V.payment.fee a := V.payment.nonneg
  by_cases zero : ∀ h ∈ Z.H, h ∉ X.H → V.payment.fee h = 0
  · rcases hist.cut (V := V) (fun _ ha => nn _ (tail.subset ha)) with
      ⟨Y,t,prev,part,cont,pos,dead⟩ | inv
    · have post := (part.mono incl).append tail
      have vanish : ∀ h ∈ Z.H, h ∉ Y.H → V.payment.fee h = 0 := by
        intro h hh no
        by_cases hx : h ∈ X.H
        · exact dead h hx no
        exact zero _ hh hx
      obtain ⟨state⟩ := post.batch seg (path.funded_from funds) agree vanish
        (track.exposure path.positive)
      have link := cont.trans path.continues
      have active := state.positive pos
      have next := link.recover_track prev.track seg state.now active state.scores
      have returned : P.Ledger (Y.refresh state.now) t :=
        .next prev (.move .start state.now) (link.recover seg state.now active state.scores)
          next (fun _ => Finset.Subset.refl _) (.inl rfl)
      exact .inl ⟨_,_,state.opening pos next part.subset a bad,returned,
        state.funded pos,part.subset,state.scores⟩
    exact .inr ⟨Z,_,l,seg,u,rfl,agree,track,tail,(inv.mono incl).append tail⟩
  push Not at zero
  obtain ⟨h,hh,out,ne⟩ := zero
  exact .inr ⟨Z,_,l,seg,u,rfl,agree,track,tail,X,hist.gates.mono incl,tail,old,
    h,hh,out,lt_of_le_of_ne (nn _ hh) ne.symm⟩

theorem Ledger.release (hist : P.Ledger X s) (funds : X.FundedRows)
    (stop : X.Stopped X a bad V) :
    PrefixOpening P X a bad V ∨ Crossing P X V := by
  obtain ⟨Z,d,l,seg,endpt,agree,path⟩ := stop.last_split
  rcases path with paid | ⟨Y,j,T,r,paid,step,pos,old⟩
  · obtain ⟨g,hg,p,hp,hz,mem⟩ := stop.reserve_witness (reserve_initial X a bad)
    exact hist.reopen funds paid seg agree endpt
      ⟨_,mem,(V.payment.live g hg p hp).trans hz⟩ a bad
  obtain ⟨u,part,track,incl⟩ := paid.extend_track hist.track
  let w (v) := (u v).across (Y.B.f v) (T.sites Y.A v)
  have more (v) : (u v).keys ⊆ (w v).keys := fun _ h => (step.keys_add _ _ _).mpr (.inl h)
  have tail : Y.GateStack (fun v => (w v).keys) Z :=
    .push .start step (fun v p hp => (step.keys_add _ _ _).mpr (.inr ⟨p,hp,rfl⟩))
  exact .inr ⟨Z,d,l,seg,w,endpt,agree,track.step paid.positive step,
    (part.mono more).append tail,Y,((hist.gates.mono incl).append part).mono more,
    tail,old,_,by rw [step.row]; simp,step.new,pos⟩

end TriangleFree.Search.Position
