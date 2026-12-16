-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchRelease
public import TriangleFree.LiveAccounting

@[expose] public section

/-!
Run one phase to completion or to its first failure of prefix
restoration. A failed phase records all the actual restarts leading
to the event and is charged to the same budget as a successful one.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {Z : Assignment n m}

def Backed (P X : Position W D K) (_ : Family n m) :=
  X.FundedRows ∧ ∃ t, P.Ledger X t

theorem Backed.stacked (h : P.Backed X X.H) : X.Stacked := by
  obtain ⟨_,_,path⟩ := h
  obtain ⟨i,st⟩ := path.gates.stack
  exact ⟨P,i,path.base,st⟩

def Stuck (P X V : Position W D K) :=
  ∃ (a : Port n m ⊕ Port n m) (bad : X.bits a ≠ X.bits (X.L.mate a)) (i k : ℕ),
    P.Backed X X.H ∧ X.Positive ∧ X.Eligible a bad ∧ X.LiveRun a bad V i k ∧
    X.Stopped X a bad V ∧ ¬PrefixOpening P X a bad V ∧ P.Crossing X V

inductive PartialPhase (P : Position W D K) : (X : Position W D K) →
    (a : Port n m ⊕ Port n m) → X.bits a ≠ X.bits (X.L.mate a) →
    Position W D K → Position W D K → ℕ → ℕ → ℕ → Prop
  | last {X V : Position W D K} {a : Port n m ⊕ Port n m}
      {bad : X.bits a ≠ X.bits (X.L.mate a)} {i k}
      (valid : P.Backed X X.H) (pos : X.Positive) (ok : X.Eligible a bad)
      (run : X.LiveRun a bad V i k) (stop : X.Stopped X a bad V)
      (no : ¬PrefixOpening P X a bad V) (inv : P.Crossing X V) :
      PartialPhase P X a bad X V 1 i k
  | more {X Y U V B : Position W D K} {a b : Port n m ⊕ Port n m}
      {bad : X.bits a ≠ X.bits (X.L.mate a)} {h : U.bits b ≠ U.bits (U.L.mate b)}
      {s t l i k} (run : X.LiveRun a bad Y s t) (stop : X.Stopped X a bad Y)
      (release : X.Opening a bad X.H Y U) (sub : U.H ⊆ X.H)
      (ok : U.Eligible b h) (same : X.SameTargets a bad U b h)
      (next : PartialPhase P U b h B V l i k) :
      PartialPhase P X a bad B V (l+1) (s+i) (t+k)

theorem PartialPhase.result (h : P.PartialPhase X a bad Y V l i k) :
    P.Stuck Y V ∧ V.value ≤ X.value ∧ l ≤ X.H.card+1 ∧
      i ≤ l*(n*m) ∧ k ≤ (i+l)*width n m := by
  induction h with
  | last valid pos ok run stop no inv =>
    exact ⟨⟨_,_,_,_,valid,pos,ok,run,stop,no,inv⟩,run.descent.1,
      Nat.succ_le_succ (Nat.zero_le _),by simpa using run.stack.length,run.bound⟩
  | @more X Y U V B a b bad h s t l i k run stop release sub _ _ _ ih =>
    have size := (release.advance stop (reserve_initial _ _ _)).1
    rw [Finset.inter_eq_right.mpr sub] at size
    obtain ⟨stuck,cost,le,ins,seg⟩ := ih
    refine ⟨stuck,cost.trans (release.cost.trans_le run.descent.1),by omega,?_,?_⟩
    · rw [Nat.succ_mul,Nat.add_comm s]
      exact Nat.add_le_add ins run.stack.length
    rw [show s+i+(l+1) = s+1+(i+l) by omega,Nat.add_mul]
    exact Nat.add_le_add run.bound seg

theorem Backed.phase (valid : P.Backed X X.H) (feas : Feasible W D Z) (pos : X.Positive)
    (entry : X.Eligible a bad) :
    (∃ Y l i k, X.Repairs a bad X.H Y l i k ∧ P.Backed Y Y.H) ∨
    ∃ B V l i k, P.PartialPhase X a bad B V l i k := by
  suffices ∀ f : ℕ, ∀ {X : Position W D K} {a : Port n m ⊕ Port n m}
      {bad : X.bits a ≠ X.bits (X.L.mate a)}, P.Backed X X.H → X.Positive → X.Eligible a bad →
      X.H.card < f → (∃ Y l i k, X.Repairs a bad X.H Y l i k ∧ P.Backed Y Y.H) ∨
        ∃ B V l i k, P.PartialPhase X a bad B V l i k from
    this _ valid pos entry (Nat.lt_succ_self _)
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro X a bad valid pos entry le
    obtain ⟨funds,_,hist⟩ := valid
    obtain ⟨V,s,t,run⟩ := (PhasePath.start entry).complete feas
    rcases run.history (.start pos entry.witnesses) with ⟨Y,paid,fix,eq⟩ | stop
    · exact .inl ⟨_,_,_,_,.done run paid fix eq,paid.funded_from funds,hist.follow paid⟩
    by_cases existsOpen : PrefixOpening P X a bad V
    · obtain ⟨U,u,release,path,full,sub,_⟩ := existsOpen
      obtain ⟨lt,b,h,ready,same,_⟩ := release.advance stop (reserve_initial _ _ _)
      have eq := Finset.inter_eq_right.mpr sub
      rw [eq] at lt
      rcases ih (X := U) ⟨full,u,path⟩ release.positive ready (by omega) with
        ⟨Y,l,i,k,rest,last⟩ | ⟨B,W,l,i,k,rest⟩
      · exact .inl ⟨_,_,_,_,.more run stop release ready same (by rw [eq]; exact rest),last⟩
      exact .inr ⟨_,_,_,_,_,.more run stop release sub ready same rest⟩
    exact .inr ⟨_,_,_,_,_,.last ⟨funds,_,hist⟩ pos entry run stop existsOpen
      ((hist.release funds stop).resolve_left existsOpen)⟩

end TriangleFree.Search.Position
