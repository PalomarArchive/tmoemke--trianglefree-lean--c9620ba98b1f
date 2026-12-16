-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveHistory

@[expose] public section

/-!
Run successive searches from the uncontracted input. A complete
phase consumes at least two ordinary incidences. Count the price
segments and contractions even when the last insertion is undone.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {Z : Assignment n m}

structure Blank (P : Position W D K) : Prop where
  empty : P.H = ∅
  groups : P.L.groups = ∅
  identity : ∀ A, P.B.project A = A
  wire : P.L.wire = W.rev
  zero : P.p = 0

theorem initial_position {F : Table n m ℚ} {d : Port n m → ℝ}
    (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z)
    (ind : IndependentOn Finset.univ d) :
    ∃ P : Position W D (perturb F d), P.Blank ∧ P.Between := by
  choose A mem top using fun v =>
    (D v).exists_max_image (shift (perturb F d) 0 v) ⟨_,feas.1 v⟩
  have act : Active (blank W) D (perturb F d) 0 A (fun _ => false) :=
    ⟨⟨(blank W).legal_zero,by simp⟩,fun v => ⟨mem v,top v⟩,by simp [blank]⟩
  let P : Position W D (perturb F d) := ⟨_,_,_,_,Stored.start W D F d ind exchange,_,_,_,act⟩
  have off : ∀ p, ¬P.L.marked p := by simp [P,Layout.marked,blank]
  exact ⟨P,⟨rfl,rfl,fun _ => rfl,rfl,rfl⟩,fun p h => (off p h).elim,
    fun p h => (off p h).elim,fun p h => (off p h).elim⟩

inductive Episodes (P : Position W D K) : Position W D K → ℕ → ℕ → ℕ → Prop
  | start (h : P.Between) : Episodes P P 0 0 0
  | next {X Y V : Position W D K} {j i k s t : ℕ} {p : Port n m}
      {bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p))}
      (past : Episodes P X j i k) (fault : p ∈ X.defects) (ok : X.Eligible (.inl p) bad)
      (run : X.LiveRun (.inl p) bad Y s t) (path : P.PaidPath V)
      (repair : X.Resolved (.inl p) bad V) (eq : V.value = Y.value) :
      Episodes P V (j+1) (i+s) (k+t)

namespace Episodes
variable (h : P.Episodes X j i k)
include h

theorem state : P.PaidPath X ∧ X.Between := by
  cases h with
  | start h => exact ⟨.start h.1 h.2.1,h⟩
  | next _ _ _ _ path repair _ => exact ⟨path,path.positive,path.witnessed,repair.agree⟩

theorem bound : X.defects.card + 2*j ≤ P.defects.card ∧
    i ≤ j*(n*m) ∧ k ≤ (i+j)*width n m := by
  induction h with
  | start => simp
  | @next X Y V j i k s t p bad _ hp ok run _ repair _ ih =>
    obtain ⟨loss,ins,cost⟩ := ih
    have save := repair.saves hp ok.toReady
    have size := run.stack.length
    have work := run.bound
    refine ⟨by omega,?_,?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add ins size
    rw [show i+s+(j+1) = i+j+(s+1) by omega,Nat.add_mul]
    exact Nat.add_le_add cost work

theorem descent : X.value ≤ P.value ∧ (k ≠ 0 → X.value < P.value) := by
  induction h with
  | start => exact ⟨le_rfl,fun e => (e rfl).elim⟩
  | @next X Y V j i k s t p bad _ _ _ run _ _ eq ih =>
    rw [eq]
    refine ⟨run.descent.1.trans ih.1,fun ne => ?_⟩
    by_cases zero : k = 0
    · exact (run.descent.2 (by omega)).trans_le ih.1
    exact run.descent.1.trans_lt (ih.2 zero)

end Episodes

def Interrupted (P X : Position W D K) : Prop :=
  ∃ (p : Port n m) (bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)))
    (Y : Position W D K) (s t : ℕ), p ∈ X.defects ∧ X.Eligible (.inl p) bad ∧
      X.LiveRun (.inl p) bad Y s t ∧ P.Stopped X (.inl p) bad Y

theorem Between.search (init : P.Between) (feas : Feasible W D Z) :
    ∃ X j i k, P.Episodes X j i k ∧ (X.Aligned ∨ P.Interrupted X) := by
  suffices ∀ f : ℕ, ∀ {X : Position W D K} {j i k : ℕ}, P.Episodes X j i k →
      X.defects.card < f → ∃ V l s t, P.Episodes V l s t ∧ (V.Aligned ∨ P.Interrupted V) from
    this _ (.start init) (Nat.lt_succ_self _)
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro X j i k h le
    obtain ⟨path,mid⟩ := h.state
    rcases Finset.eq_empty_or_nonempty X.defects with e | ⟨p,hp⟩
    · exact ⟨_,_,_,_,h,.inl (mid.done e)⟩
    obtain ⟨bad,ok⟩ := mid.start hp
    obtain ⟨Y,s,t,run⟩ := (PhasePath.start ok).complete feas
    rcases run.history path with ⟨V,paid,repair,eq⟩ | stop
    · have save := repair.saves hp ok.toReady
      exact ih (.next h hp ok run paid repair eq) (by omega)
    exact ⟨_,_,_,_,h,.inr ⟨p,bad,Y,s,t,hp,ok,run,stop⟩⟩

end TriangleFree.Search.Position
