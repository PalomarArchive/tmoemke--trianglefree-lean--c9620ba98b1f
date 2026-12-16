-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePhaseStart
public import TriangleFree.LiveGuided

@[expose] public section

/-!
A prefix records an ordered sequence of bounded price searches and
actual contractions. Its last position is the start of the next price
search. The two counters are contractions and price segments.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {hv : V.bits b ≠ V.bits (V.L.mate b)}

def width (n m : ℕ) := (2*(n*m)+1)*(n*m+1)

/-- The prefix only grows when a collision is contracted. In particular
we do not count arbitrary switches as structural progress. -/
inductive PhasePath (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) :
    (Y : Position W D K) → (b : Port n m ⊕ Port n m) →
      Y.bits b ≠ Y.bits (Y.L.mate b) → ℕ → ℕ → Prop
  | start (eligible : X.Eligible a bad) : PhasePath X a bad X a bad 0 0
  | push {Y V U : Position W D K} {b : Port n m ⊕ Port n m}
      {hy : Y.bits b ≠ Y.bits (Y.L.mate b)} {hv : V.bits b ≠ V.bits (V.L.mate b)}
      {i k l j : ℕ} {A c} {act : Active V.L V.S V.G V.p A c}
      {T : V.L.Round j} {r : Port n m}
      (prev : PhasePath X a bad Y b hy i k)
      (tr : Y.Trace V l) (guided : Y.Guided b V l) (budget : l ≤ width n m) (quiet : l ≠ 0 → Y.Quiet b hy)
      (positive : V.Positive) (hit : (V.net b hv).Collision)
      (frozen : ∀ z, (V.net b hv).Target z → directions A c z = V.bits z)
      (step : (V.refresh act).Step T U r)
      (fixed : V.SameTargets b hv U (.inl r) step.fresh_bad) :
      PhasePath X a bad U (.inl r) step.fresh_bad (i+1) (k+l)

namespace PhasePath
variable (path : X.PhasePath a bad Y b hy i k)
include path

theorem stack : X.Stack Y i := by
  induction path with
  | start => exact .start
  | push _ tr _ _ _ _ _ _ step _ ih => exact .push (.move (tr.stack ih) _) step

theorem eligible : Y.Eligible b hy := by
  induction path with
  | start h => exact h
  | push _ tr _ _ _ pos _ _ step _ ih =>
    exact step.eligible pos (step.witnessed (tr.witnessed ih.witnesses))

theorem fixed : X.SameTargets a bad Y b hy := by
  induction path with
  | start => exact ⟨fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | push _ tr _ _ _ _ _ _ _ fixed ih => exact (ih.trans (tr.fixed _)).trans fixed

theorem descent : Y.value ≤ X.value ∧ (k ≠ 0 → Y.value < X.value) := by
  induction path with
  | start => exact ⟨le_rfl,fun h => (h rfl).elim⟩
  | @push _ V _ _ _ _ _ k l _ _ _ act _ _ _ tr _ _ _ _ _ _ step _ ih =>
    rw [step.cap,(V.stable_switch act).1]
    refine ⟨tr.descent.1.trans ih.1,fun h => ?_⟩
    by_cases zero : k = 0
    · exact (tr.descent.2 (by omega)).trans_le ih.1
    exact tr.descent.1.trans_lt (ih.2 zero)

theorem bound : k ≤ i * width n m := by
  induction path with
  | start => simp
  | push _ _ _ le _ _ _ _ _ _ ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih le

end PhasePath

/-- Resolving the current fault either leaves every target in place or
also removes one target. All remaining bits stay fixed. -/
structure Resolved (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (Y : Position W D K) : Prop where
  agree : ∀ p : Port n m, Y.L.marked p → Y.A p.1 p.2 = Y.c p
  exactly :
    (∀ p : Port n m, Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 ↔
      (X.net a bad).Target (.inl p)) ∨
    ∃ t : Port n m, (X.net a bad).Target (.inl t) ∧
      ∀ p : Port n m, Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 ↔
        (X.net a bad).Target (.inl p) ∧ p ≠ t ∧ p ≠ X.L.wire t
  frozen : ∀ p : Port n m, Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 →
    Y.A p.1 p.2 = X.A p.1 p.2

theorem Ready.plain (ready : X.Ready a bad) {p : Port n m}
    (target : (X.net a bad).Target (.inl p)) :
    X.L.mate (.inl p) = .inl (X.L.wire p) := by
  have off : ¬ X.L.marked p := fun hp => ready.others p hp target
  simp [Layout.mate,off]

theorem SameTargets.wire (same : X.SameTargets a bad Y b hy)
    (ready : X.Ready a bad) (next : Y.Ready b hy) {p : Port n m}
    (target : (Y.net b hy).Target (.inl p)) : Y.L.wire p = X.L.wire p := by
  have old := (same.target _).mp target
  have e := same.mates _ old
  rw [ready.plain old,next.plain target] at e
  exact Sum.inl.inj e

theorem Resolved.sub (h : X.Resolved a bad Y) (p : Port n m)
    (hp : Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2) : (X.net a bad).Target (.inl p) := by
  rcases h.exactly with all | ⟨_,_,other⟩
  · exact (all p).mp hp
  exact ((other p).mp hp).1

theorem Resolved.before (h : Y.Resolved b hy U) (same : X.SameTargets a bad Y b hy)
    (ready : X.Ready a bad) (next : Y.Ready b hy) : X.Resolved a bad U := by
  refine ⟨h.agree,?_,fun p hp => (h.frozen p hp).trans
    (same.bits _ ((same.target _).mp (h.sub p hp)))⟩
  rcases h.exactly with all | ⟨t,target,other⟩
  · exact .inl fun p => (all p).trans (same.target _)
  refine .inr ⟨t,(same.target _).mp target,fun p => ?_⟩
  rw [other,same.target,same.wire ready next target]

theorem Eligible.trace (h : X.Eligible a bad) (tr : X.Trace Y k)
    {fault : Y.bits a ≠ Y.bits (Y.L.mate a)} (ready : Y.Ready a fault)
    (pos : k ≠ 0 → Y.Positive) : Y.Eligible a fault := by
  by_cases zero : k = 0
  · obtain rfl := tr.zero zero
    exact h
  exact ⟨ready,.inl (pos zero)⟩

end TriangleFree.Search.Position
