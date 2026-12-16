-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveExpiry

@[expose] public section

/-!
Histories between positive positions. Only verified price segments,
maximizing switches at unchanged prices, and paid insertions are kept.
An immediate undo on a hit discards precisely the last insertion.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {Z : Assignment n m}

inductive PaidPath (X : Position W D K) : Position W D K → Prop
  | start (pos : X.Positive) (wit : X.Witnessed) : PaidPath X X
  | switch {Y : Position W D K} {A c} (prev : PaidPath X Y)
      (act : Active Y.L Y.S Y.G Y.p A c) : PaidPath X (Y.refresh act)
  | move {Y U : Position W D K} {k} (prev : PaidPath X Y)
      (tr : Y.Trace U k) (pos : U.Positive) : PaidPath X U
  | insert {Y V U : Position W D K} {j k} {T : Y.L.Round j} {r}
      (prev : PaidPath X Y) (step : Y.Step T V r)
      (tr : V.Trace U k) (pos : U.Positive) : PaidPath X U

namespace PaidPath
variable (h : X.PaidPath Y)
include h

theorem positive : Y.Positive := by
  induction h with
  | start pos => exact pos
  | switch _ _ ih => exact ih
  | move _ _ pos => exact pos
  | insert _ _ _ pos => exact pos

theorem witnessed : Y.Witnessed := by
  induction h with
  | start _ wit => exact wit
  | switch _ _ ih => exact ih
  | move _ tr _ ih => exact tr.witnessed ih
  | insert _ step tr _ ih => exact tr.witnessed (step.witnessed ih)

theorem stack : ∃ i, X.Stack Y i := by
  induction h with
  | start => exact ⟨0,.start⟩
  | switch _ act ih =>
    obtain ⟨i,st⟩ := ih
    exact ⟨i,.move st act⟩
  | move _ tr _ ih =>
    obtain ⟨i,st⟩ := ih
    exact ⟨i,tr.stack st⟩
  | insert _ step tr _ ih =>
    obtain ⟨i,st⟩ := ih
    exact ⟨i+1,tr.stack (.push st step)⟩

theorem descent : Y.value ≤ X.value := by
  induction h with
  | start => exact le_rfl
  | @switch V _ _ _ act ih => exact (V.stable_switch act).1.trans_le ih
  | move _ tr _ ih => exact tr.descent.1.trans ih
  | insert _ step tr _ ih => exact tr.descent.1.trans (step.cap.trans_le ih)

end PaidPath

def Pending (X Y : Position W D K) (b : Port n m ⊕ Port n m) :=
  X.PaidPath Y ∨ ∃ (V : Position W D K) (j : ℕ) (T : V.L.Round j) (r : Port n m),
    X.PaidPath V ∧ V.Step T Y r ∧ b = .inl r

theorem Pending.finish (h : P.Pending Y b) (tr : Y.Trace V k) (pos : V.Positive) :
    P.PaidPath V := by
  rcases h with old | ⟨_,_,_,_,old,step,_⟩
  · exact .move old tr pos
  exact .insert old step tr pos

theorem PhasePath.pending (path : X.PhasePath a bad Y b hy i k)
    (start : P.PaidPath X) : P.Pending Y b := by
  induction path with
  | start => exact .inl start
  | @push _ _ _ _ _ _ _ _ _ _ _ _ act _ _ _ tr _ _ _ pos _ _ step _ ih =>
    exact .inr ⟨_,_,_,_,.switch (ih.finish tr pos) act,step,rfl⟩

/-- This conclusion retains the actual predecessor in the history.
It avoids choosing a potentially different parent having the same
compressed words and prices. -/
theorem Pending.undo (pending : P.Pending Y b) (no : ¬Y.Positive)
    (hit : (Y.net b hy).Hit) (same : X.SameTargets a bad Y b hy)
    (ready : X.Ready a bad) (next : Y.Ready b hy) :
    ∃ U, P.PaidPath U ∧ X.Resolved a bad U ∧ U.value = Y.value := by
  obtain ⟨V,j,T,r,old,step,rfl⟩ := pending.resolve_left (fun h => no h.positive)
  obtain ⟨A,c,act,t,ht,agree,exactly,keep,eq,_⟩ := step.undo_hit hit
  have done : Y.Resolved (.inl r) step.fresh_bad (V.refresh act) := by
    refine ⟨agree,.inr ⟨t,(step.insertion_targets t).mpr ht,fun p => ?_⟩,keep⟩
    rw [step.insertion_targets]
    exact exactly p
  exact ⟨_,.switch old act,done.before same ready next,eq⟩

def Stopped (P X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (V : Position W D K) : Prop :=
  X.Expired a bad V ∧
  ∃ (Y : Position W D K) (b : Port n m ⊕ Port n m) (hy : Y.bits b ≠ Y.bits (Y.L.mate b))
    (i k l : ℕ), P.Pending Y b ∧ X.PhasePath a bad Y b hy i k ∧
    Y.Guided b V l ∧ Y.Expires b V l

theorem Guided.positive_of_ready (walk : X.Guided b Y k) (ready : Y.Ready b hy)
    (hk : k ≠ 0) : Y.Positive := by
  cases walk with
  | start => contradiction
  | @extend V i hv t _ _ Q seg =>
    apply not_not.mp
    intro no
    obtain ⟨p,⟨g,hg,hp⟩,neg,z⟩ := seg.endpoint.mpr no
    obtain ⟨r,⟨hr,yes⟩,_⟩ := V.now.single g hg
    have root : (V.net b hv).Root (.inr r) := ready.free g hg p hp z r hr yes
    rw [Q.outer Q.down hg hp hr yes (.start root)] at neg
    exact (by norm_num : ¬ (1 : ℝ) < 0) neg

theorem LiveRun.history (run : X.LiveRun a bad U i k) (start : P.PaidPath X) :
    (∃ V, P.PaidPath V ∧ X.Resolved a bad V ∧ V.value = U.value) ∨
    P.Stopped X a bad U := by
  cases run with
  | @expires Y V b hy _ _ l path tr guided _ _ last =>
    have nonempty : l ≠ 0 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := last
      omega
    refine .inr ⟨⟨?_,path.old_zero guided nonempty,?_⟩,Y,b,hy,_,_,_,path.pending start,
      path,guided,last⟩
    · obtain ⟨Z,j,h,d,t,seg,tj,q,vanish,eq,_⟩ := last
      exact ⟨Z,b,h,d,t,seg,q,path.fixed.trans (tj.fixed h),vanish,eq⟩
    obtain ⟨_,_,_,_,_,_,_,_,⟨p,⟨g,hg,hp⟩,_,z⟩,eq,_⟩ := last
    rw [eq]
    exact ⟨g,hg,p,hp,z⟩
  | @repair Y V b hy hv _ _ l _ _ path tr guided _ _ next event act h =>
    have pending := path.pending start
    have same := path.fixed.trans (tr.fixed hv)
    left
    by_cases pos : V.Positive
    · exact ⟨_,.switch (pending.finish tr pos) act,h.before same path.origin.toReady next.toReady,rfl⟩
    have zero : l = 0 := by_contra fun ne => pos (guided.positive_of_ready next.toReady ne)
    obtain rfl := tr.zero zero
    have hit := (event.resolve_left (fun c => pos c.2)).2
    obtain ⟨U,prev,done,eq⟩ := pending.undo pos hit same path.origin.toReady next.toReady
    exact ⟨U,prev,done,eq.trans (V.stable_switch act).1.symm⟩

end TriangleFree.Search.Position
