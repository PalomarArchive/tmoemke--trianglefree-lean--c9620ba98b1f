-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveBare

@[expose] public section

/-!
Repeated phases with arbitrary numbers of one-row releases. Count
the actual runs, including the run interrupted by each such release.
The base always refers to the last time the whole stack was empty.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P Q : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {Z : Assignment n m}

inductive RoundTrip (P X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) :
    Position W D K → Position W D K → ℕ → Prop
  | direct {Y V : Position W D K} {i k : ℕ} (run : X.LiveRun a bad Y i k)
      (paid : P.PaidPath V) (repair : X.Resolved a bad V) (eq : V.value = Y.value) :
      RoundTrip P X a bad P V 1
  | restart {U Y V : Position W D K} {i k : ℕ} {b : Port n m ⊕ Port n m}
      {hz : U.bits b ≠ U.bits (U.L.mate b)}
      (reset : P.Reset X a bad U b hz) (run : U.LiveRun b hz Y i k)
      (paid : U.PaidPath V) (repair : X.Resolved a bad V) (eq : V.value = Y.value) :
      RoundTrip P X a bad U V 2

theorem RoundTrip.result (h : P.RoundTrip X a bad Q V i) (base : P.Bare) :
    Q.Bare ∧ Q.PaidPath V ∧ X.Resolved a bad V ∧ V.value ≤ X.value ∧ 1 ≤ i ∧ i ≤ 2 := by
  cases h with
  | direct run path repair eq =>
    exact ⟨base,path,repair,eq.trans_le run.descent.1,by decide,by decide⟩
  | restart reset run path repair eq =>
    obtain ⟨_,_,_,prev,_,_,fresh,_,_,same,_⟩ := reset
    exact ⟨fresh,path,repair,(eq.trans_le run.descent.1).trans
      (same.trans_le prev.descent.1),by decide,by decide⟩

def DeepStop (P X : Position W D K) : Prop :=
  ∃ (p : Port n m) (bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)))
    (Y : Position W D K) (s t : ℕ), p ∈ X.defects ∧ X.Eligible (.inl p) bad ∧
      X.LiveRun (.inl p) bad Y s t ∧ P.Stopped X (.inl p) bad Y ∧ 2 ≤ Y.H.card

inductive Series (P : Position W D K) : Position W D K → Position W D K → ℕ → ℕ → Prop
  | start (blank : P.Blank) (mid : P.Between) : Series P P P 0 0
  | next {Q X U V : Position W D K} {p : Port n m} {i j l : ℕ}
      {bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p))}
      (past : Series P Q X j i) (hp : p ∈ X.defects) (ok : X.Eligible (.inl p) bad)
      (trip : Q.RoundTrip X (.inl p) bad U V l) :
      Series P U V (j+1) (i+l)

theorem Series.state (h : P.Series Q X j i) :
    Q.Bare ∧ Q.PaidPath X ∧ X.Between ∧ X.value ≤ P.value ∧
    X.defects.card + 2*j ≤ P.defects.card ∧ j ≤ i ∧ i ≤ 2*j := by
  induction h with
  | start blank mid => exact ⟨blank.bare,.start mid.1 mid.2.1,mid,le_rfl,by simp,le_rfl,le_rfl⟩
  | next _ hp ok trip ih =>
    obtain ⟨base,_,_,cost,loss,_,_⟩ := ih
    obtain ⟨fresh,paid,repair,le,_,_⟩ := trip.result base
    have save := repair.saves hp ok.toReady
    exact ⟨fresh,paid,⟨paid.positive,paid.witnessed,repair.agree⟩,le.trans cost,
      by omega,by omega,by omega⟩

theorem Series.search (hist : P.Series Q X j i) (feas : Feasible W D Z) :
    ∃ B V l s, P.Series B V l s ∧ (V.Aligned ∨ B.DeepStop V) := by
  suffices ∀ f : ℕ, ∀ {Q X : Position W D K} {j i : ℕ}, P.Series Q X j i →
      X.defects.card < f → ∃ B V l s, P.Series B V l s ∧ (V.Aligned ∨ B.DeepStop V) from
    this _ hist (Nat.lt_succ_self _)
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro Q X j i h le
    obtain ⟨base,paid,mid,_⟩ := h.state
    rcases Finset.eq_empty_or_nonempty X.defects with e | ⟨p,hp⟩
    · exact ⟨_,_,_,_,h,.inl (mid.done e)⟩
    obtain ⟨bad,ok⟩ := mid.start hp
    obtain ⟨Y,s,t,run⟩ := (PhasePath.start ok).complete feas
    rcases run.history paid with ⟨V,path,repair,eq⟩ | stop
    · have save := repair.saves hp ok.toReady
      exact ih (.next h hp ok (.direct run path repair eq)) (by omega)
    by_cases small : Y.H.card ≤ 1
    · obtain ⟨U,z,hz,baseU,faults,scores,val,pos,entry,same⟩ := stop.one base small
      have reset : Q.Reset X (.inl p) bad U z hz :=
        ⟨Y,s,t,run,stop,small,baseU,faults,scores,val,pos,entry,same⟩
      obtain ⟨R,V,w,u,live,path,repair,eq⟩ := reset.finish ok.toReady feas
      have save := repair.saves hp ok.toReady
      exact ih (.next h hp ok (.restart reset live path repair eq)) (by omega)
    exact ⟨_,_,_,_,h,.inr ⟨p,bad,Y,s,t,hp,ok,run,stop,by omega⟩⟩

end TriangleFree.Search.Position
