-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTop
public import TriangleFree.LiveReserve
public import TriangleFree.LiveEpisodes

@[expose] public section

/-!
A local opening at a price event must restore the words and the
protected assignments. No bound on the number of openings is assumed.
The reserve shrinks even if many hidden rows are exposed at once.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {R : Family n m} {Z : Assignment n m}

theorem Reserve.restrict (h : X.Reserve a bad R) : X.Reserve a bad (R ∩ X.H) :=
  fun g hg => (h g hg).imp_left fun mem => Finset.mem_inter.mpr ⟨mem,X.B.frame.old g hg⟩

structure Opening (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (R : Family n m) (V U : Position W D K) : Prop where
  positive : U.Positive
  witnesses : U.Witnessed
  faults : V.SameFaults U
  cost : U.value = V.value
  shed : ∀ g ∈ V.L.groups, ∀ p ∈ g, V.p p = 0 → g.image V.B.frame.lab ∉ U.H
  carry : ∀ z, ∀ h : U.bits z ≠ U.bits (U.L.mate z),
    X.SameTargets a bad U z h → U.Reserve z h R

theorem Opening.advance (release : X.Opening a bad R V U) (stop : P.Stopped X a bad V)
    (pool : X.Reserve a bad R) :
    (R ∩ U.H).card < R.card ∧
    ∃ b, ∃ h : U.bits b ≠ U.bits (U.L.mate b),
      U.Eligible b h ∧ X.SameTargets a bad U b h ∧ U.Reserve b h (R ∩ U.H) := by
  obtain ⟨b,h,ok,same⟩ := stop.1.last.restart release.faults release.witnesses release.positive
  refine ⟨?_,b,h,ok,same,(release.carry b h same).restrict⟩
  apply Finset.card_lt_card
  refine ⟨Finset.inter_subset_left,fun sub => ?_⟩
  obtain ⟨g,hg,p,hp,zero,mem⟩ := stop.reserve_witness pool
  exact release.shed g hg p hp zero (Finset.mem_inter.mp (sub mem)).2

/-- An invariant on positive starts may depend on the actual remaining
reserve. The first field handles a completed phase. The second requires
only a local operation at a stopped run, with no future run or decrease
in a progress measure in its conclusion. -/
structure LocalRules (ok : Position W D K → Family n m → Prop) : Prop where
  finish : ∀ {X Y : Position W D K} {R}, ok X R → X.PaidPath Y → Y.Between → ok Y Y.H
  release : ∀ {X V : Position W D K} {R} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {i k},
    ok X R → X.Positive → X.Eligible a bad → X.Reserve a bad R →
    X.LiveRun a bad V i k → X.Stopped X a bad V →
    ∃ U, X.Opening a bad R V U ∧ ok U (R ∩ U.H)

/-- The three counts record price searches between releases, actual
insertions (including immediate undo), and individual segments. -/
inductive Repairs : (X : Position W D K) → (a : Port n m ⊕ Port n m) →
    X.bits a ≠ X.bits (X.L.mate a) → Family n m →
    Position W D K → ℕ → ℕ → ℕ → Prop
  | done {X : Position W D K} {a : Port n m ⊕ Port n m}
      {bad : X.bits a ≠ X.bits (X.L.mate a)} {R : Family n m}
      {Y V : Position W D K} {i k} (run : X.LiveRun a bad Y i k)
      (paid : X.PaidPath V) (fixed : X.Resolved a bad V) (eq : V.value = Y.value) :
      Repairs X a bad R V 1 i k
  | more {X : Position W D K} {a : Port n m ⊕ Port n m}
      {bad : X.bits a ≠ X.bits (X.L.mate a)} {R : Family n m}
      {Y U V : Position W D K} {b : Port n m ⊕ Port n m}
      {h : U.bits b ≠ U.bits (U.L.mate b)} {s t l i k}
      (run : X.LiveRun a bad Y s t) (stop : X.Stopped X a bad Y)
      (release : X.Opening a bad R Y U)
      (ok : U.Eligible b h) (same : X.SameTargets a bad U b h)
      (next : Repairs U b h (R ∩ U.H) V l i k) :
      Repairs X a bad R V (l+1) (s+i) (t+k)

theorem Repairs.result (h : X.Repairs a bad R Y l i k) (start : X.Ready a bad)
    (pool : X.Reserve a bad R) :
    X.Resolved a bad Y ∧ Y.Between ∧ Y.value ≤ X.value ∧ l ≤ R.card+1 ∧
      i ≤ l*(n*m) ∧ k ≤ (i+l)*width n m := by
  induction h with
  | done run paid fixed eq =>
    exact ⟨fixed,⟨paid.positive,paid.witnessed,fixed.agree⟩,eq.trans_le run.descent.1,
      Nat.succ_le_succ (Nat.zero_le _),by simpa using run.stack.length,run.bound⟩
  | @more X a bad R V U Y b hb s t l i k run stop release ok same _ ih =>
    have size := (release.advance stop pool).1
    obtain ⟨res,mid,cost,le,ins,seg⟩ := ih ok.toReady (release.carry _ _ same).restrict
    refine ⟨res.before same start ok.toReady,mid,
      cost.trans (release.cost.trans_le run.descent.1),by omega,?_,?_⟩
    · rw [Nat.succ_mul, Nat.add_comm s]
      exact Nat.add_le_add ins run.stack.length
    rw [show s+i+(l+1) = s+1+(i+l) by omega,Nat.add_mul]
    exact Nat.add_le_add run.bound seg

theorem LocalRules.repair {ok : Position W D K → Family n m → Prop}
    (rules : LocalRules ok) (feas : Feasible W D Z) (valid : ok X R) (pos : X.Positive)
    (entry : X.Eligible a bad) (pool : X.Reserve a bad R) :
    ∃ Y l i k, X.Repairs a bad R Y l i k ∧ ok Y Y.H := by
  suffices ∀ f : ℕ, ∀ {X : Position W D K} {R} {a : Port n m ⊕ Port n m}
      {bad : X.bits a ≠ X.bits (X.L.mate a)}, ok X R → X.Positive → X.Eligible a bad →
      X.Reserve a bad R → R.card < f → ∃ Y l i k, X.Repairs a bad R Y l i k ∧ ok Y Y.H from
    this _ valid pos entry pool (Nat.lt_succ_self _)
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro X R a bad valid pos entry pool le
    obtain ⟨V,s,t,run⟩ := (PhasePath.start entry).complete feas
    rcases run.history (.start pos entry.witnesses) with ⟨Y,paid,fix,eq⟩ | stop
    · exact ⟨_,_,_,_,.done run paid fix eq,
        rules.finish valid paid ⟨paid.positive,paid.witnessed,fix.agree⟩⟩
    obtain ⟨U,release,next⟩ := rules.release valid pos entry pool run stop
    obtain ⟨lt,b,h,ready,same,keep⟩ := release.advance stop pool
    obtain ⟨Y,l,i,k,rest,last⟩ := ih next release.positive ready keep (by omega)
    exact ⟨_,_,_,_,.more run stop release ready same rest,last⟩

end TriangleFree.Search.Position
