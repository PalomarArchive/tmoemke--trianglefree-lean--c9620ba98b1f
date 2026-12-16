-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchRestore
public import TriangleFree.BatchUnsorted

@[expose] public section

/-!
Reduction to an order obstruction. Keep all positive histories and
the actual releases from the original start. A failure of the static
rule has to survive every choice of the retained prefix, including
an alternative ordering at the same prices.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m i k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P Z V : Position W D K} {R : Family n m} {J : Fin n → List (ParitySite m)}
    {a b : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)}

inductive Accessed (P : Position W D K) : Position W D K → Prop
  | start : Accessed P P
  | follow {X Y : Position W D K} (old : Accessed P X) (paid : X.PaidPath Y) : Accessed P Y
  | restart {X V Y : Position W D K} {a : Port n m ⊕ Port n m}
      {bad : X.bits a ≠ X.bits (X.L.mate a)} {i k} {R : Family n m}
      (old : Accessed P X) (valid : P.Recorded X R) (pos : X.Positive) (ok : X.Eligible a bad)
      (pool : X.Reserve a bad R) (run : X.LiveRun a bad V i k)
      (stop : X.Stopped X a bad V) (release : X.Opening a bad R V Y)
      (next : P.Recorded Y (R ∩ Y.H)) : Accessed P Y

theorem Accessed.value (h : P.Accessed X) : X.value ≤ P.value := by
  induction h with
  | start => exact le_rfl
  | follow _ paid ih => exact paid.descent.trans ih
  | restart _ _ _ _ _ run _ release _ ih => exact release.cost.trans_le (run.descent.1.trans ih)

def Supported (P X : Position W D K) (R : Family n m) :=
  P.Accessed X ∧ P.Recorded X R

def NoStaticCut (P V : Position W D K) :=
  ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l),
    V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
    Z.Positive ∧ Z.FundedRows ∧ (∃ J, P.Replay Z J) ∧
    ∀ J, P.Replay Z J → ¬P.SortedCut Z J V ∧
      P.Inverted (fun v => (forestAt J v).keys) Z V

def UnresolvedOrder (P : Position W D K) :=
  ∃ (X V : Position W D K) (R : Family n m) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (i k : ℕ),
    P.Supported X R ∧ X.Positive ∧ X.Eligible a bad ∧ X.Reserve a bad R ∧
    X.LiveRun a bad V i k ∧ X.Stopped X a bad V ∧
    (¬∃ U, X.Opening a bad R V U ∧ P.Recorded U (R ∩ U.H)) ∧ P.NoStaticCut V ∧
    V.value ≤ P.value ∧ V.H.card ≤ n*m ∧ k ≤ (n*m+1)*width n m

theorem Supported.release (valid : P.Supported X R) (pos : X.Positive) (ok : X.Eligible a bad)
    (pool : X.Reserve a bad R) (run : X.LiveRun a bad V i k)
    (stop : X.Stopped X a bad V) :
    (∃ U, X.Opening a bad R V U ∧ P.Supported U (R ∩ U.H)) ∨ P.UnresolvedOrder := by
  obtain ⟨past,rec⟩ := valid
  by_cases h : ∃ U, X.Opening a bad R V U ∧ P.Recorded U (R ∩ U.H)
  · obtain ⟨U,release,next⟩ := h
    exact .inl ⟨U,release,.restart past rec pos ok pool run stop release next,next⟩
  obtain ⟨L,hist⟩ := rec.2.2.2
  obtain ⟨Z,d,l,seg,b,hz,endpt,agree,same,positive,funds,someReplay,keep⟩ :=
    stop.replay_mid pool rec.1 hist
  have fail : P.NoStaticCut V := by
    refine ⟨Z,d,l,seg,endpt,agree,positive,funds,someReplay,fun J replay => ?_⟩
    have missing : ¬P.SortedCut Z J V := by
      intro cut
      obtain ⟨U,opening,next,_⟩ :=
        cut.opening rec pool run stop seg endpt agree same positive funds replay keep
      exact h ⟨U,opening,next⟩
    have nn : ∀ h ∈ Z.H, 0 ≤ V.payment.fee h := by
      subst V
      exact (Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.nonneg
    exact ⟨missing,(replay.static.split nn).resolve_left missing⟩
  obtain ⟨O,j,base,st⟩ := rec.stacked
  have stack : V.Stacked := ⟨O,_,base,st.append run.stack⟩
  exact .inr ⟨X,V,R,a,bad,i,k,⟨past,rec⟩,pos,ok,pool,run,stop,h,fail,
    run.descent.1.trans past.value,stack.bound,run.bound.trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right run.stack.length _))⟩

theorem local_of_order (no : ¬P.UnresolvedOrder) : LocalRules P.Supported := by
  refine ⟨fun valid path _ => ⟨valid.1.follow path,valid.2.follow path⟩,?_⟩
  intro X V R a bad i k valid pos ok pool run stop
  exact (valid.release pos ok pool run stop).resolve_right no

end TriangleFree.Search.Position
