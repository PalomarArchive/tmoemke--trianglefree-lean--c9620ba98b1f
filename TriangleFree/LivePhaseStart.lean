-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRestart
public import TriangleFree.LiveTrace
public import TriangleFree.FreshReturn
public import TriangleFree.LiveHit

@[expose] public section

/-!
A search can start at positive charges or immediately after a certified
insertion. The distinction matters because a zero price at insertion
does not by itself rule out a collision. A new search after a
contraction keeps every target wire, its two ports and both bits.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {a b e : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {by' : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {bz : Z.bits e ≠ Z.bits (Z.L.mate e)} {r : Port n m}

namespace Step
variable {T : X.L.Round k} (step : X.Step T Y r)
include step

theorem survives_mark {p} (mark : X.L.marked p) (away : T.away p) : Y.L.marked p := by
  obtain ⟨g,hg,hp⟩ := mark
  by_cases used : ∃ i, T.visit i = some g
  · obtain ⟨i,hi⟩ := used
    apply step.fresh_mark
    exact T.mem_fresh.mpr ⟨i,by rw [T.group_center hi]; exact Finset.mem_filter.mpr ⟨hp,away⟩⟩
  rw [step.layout]
  exact ⟨g,(T.mem_next step.pos).mpr (.inr (T.mem_untouched.mpr
    ⟨hg,fun i h => used ⟨i,h⟩⟩)),hp⟩

/-- At every consumed mark the old turn already witnesses both bits.
Every surviving mark has the same projection and the same paid score. -/
theorem parent_witnessed (wit : Y.Witnessed) : X.Witnessed := by
  intro p hp
  by_cases away : T.away p
  · obtain ⟨U,peak,off⟩ := wit p (step.survives_mark hp away)
    rw [step.same_score] at peak
    rw [step.sites] at off
    exact ⟨U,peak,(T.project_outside X.A (fun v => X.B.f v U) p away).symm.trans off⟩
  have turn : ∃ q, Link X.S X.current X.A p q := by
    unfold Layout.Round.away Layout.Round.off at away
    push Not at away
    obtain ⟨i,h⟩ := away
    have link := step.allowed.turns i
    by_cases left : Sum.inl p = T.C.left i
    · rw [← left] at link
      cases eq : T.C.right i <;> rw [eq] at link
      · exact ⟨_,link⟩
      exact False.elim link
    rw [← h left] at link
    cases eq : T.C.left i <;> rw [eq] at link
    · exact ⟨_,Link.symm link⟩
    exact False.elim link
  obtain ⟨q,link⟩ := turn
  have zero : ∃ U, MaxWord (X.S p.1) (X.current p.1) U ∧ U p.2 = false := by
    cases h : X.A p.1 p.2 with
    | false => exact ⟨_,X.now.peak p.1,h⟩
    | true => exact ⟨_,link.2.2,by simp [flip,h]⟩
  obtain ⟨U,peak,off⟩ := zero
  rw [X.B.dom] at peak
  obtain ⟨V,best,eq,_⟩ := (X.payment.fiber p.1).lift peak
  exact ⟨V,best,by rw [eq,off]⟩

end Step

structure Eligible (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) : Prop extends X.Ready a bad where
  entry : X.Positive ∨
    ∃ (P : Position W D K) (j : ℕ) (T : P.L.Round j) (r : Port n m),
      P.Positive ∧ P.Step T X r ∧ a = .inl r

theorem Step.eligible {T : X.L.Round k} (step : X.Step T Y r) (pos : X.Positive)
    (wit : Y.Witnessed) : Y.Eligible (.inl r) step.fresh_bad :=
  ⟨step.ready pos wit,.inr ⟨X,k,T,r,pos,step,rfl⟩⟩

theorem Ordinary.eligible (ord : X.Ordinary) (wit : X.Witnessed) :
    ∃ a : Port n m ⊕ Port n m, ∃ bad, X.Eligible a bad := by
  obtain ⟨a,bad,h⟩ := ord.ready wit
  exact ⟨a,bad,h,.inl ord.1⟩

theorem Resumed.eligible (res : X.Resumed) :
    ∃ a : Port n m ⊕ Port n m, ∃ bad, X.Eligible a bad := by
  rcases res with ⟨wit,⟨ord,_⟩ | ⟨_,_,P,j,T,r,pos,_,step⟩⟩
  · exact ord.eligible wit
  exact ⟨_,_,step.eligible pos wit⟩

theorem Eligible.positive (start : X.Eligible a bad) (hit : (X.net a bad).Collision) :
    X.Positive := by
  rcases start.entry with pos | ⟨_,_,_,_,_,step,rfl⟩
  · exact pos
  exact (step.no_collision bad hit).elim

/-- These equalities transport the names of all prescribed wires
through arbitrary later searches with a possibly different root. -/
structure SameTargets (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (Y : Position W D K) (b : Port n m ⊕ Port n m)
    (by' : Y.bits b ≠ Y.bits (Y.L.mate b)) : Prop where
  target : ∀ z, (Y.net b by').Target z ↔ (X.net a bad).Target z
  bits : ∀ z, (X.net a bad).Target z → Y.bits z = X.bits z
  mates : ∀ z, (X.net a bad).Target z → Y.L.mate z = X.L.mate z

theorem SameTargets.trans (h : X.SameTargets a bad Y b by') (g : Y.SameTargets b by' Z e bz) :
    X.SameTargets a bad Z e bz :=
  ⟨fun z => (g.target z).trans (h.target z),
    fun z hz => (g.bits z ((h.target z).mpr hz)).trans (h.bits z hz),
    fun z hz => (g.mates z ((h.target z).mpr hz)).trans (h.mates z hz)⟩

theorem Trace.fixed (tr : X.Trace Y k) (fault : Y.bits a ≠ Y.bits (Y.L.mate a)) :
    X.SameTargets a bad Y a fault := by
  obtain ⟨_,act,rfl⟩ := tr.as_refresh
  exact ⟨fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Ready.step_targets (ready : X.Ready a bad)
    {A c} {act : Active X.L X.S X.G X.p A c} {T : X.L.Round k}
    (step : (X.refresh act).Step T Y r)
    (fresh : Y.Ready (.inl r) step.fresh_bad)
    (fixed : ∀ z, ((Y.net (.inl r) step.fresh_bad).Target z ↔ (X.net a bad).Target z) ∧
      ((X.net a bad).Target z → Y.bits z = X.bits z)) :
    X.SameTargets a bad Y (.inl r) step.fresh_bad := by
  refine ⟨fun z => (fixed z).1,fun z => (fixed z).2,?_⟩
  rintro (p | p) hz
  · have off : ¬X.L.marked p := fun hp => ready.others p hp hz
    have ne := (fresh.center_targets (step.fresh_mark step.root) (.inl rfl) p).mp
      ((fixed _).1.mpr hz)
    rw [show X.L.mate (.inl p) = .inl (X.L.wire p) by simp [Layout.mate,off]]
    exact (step.old_ordinary ((step.ordinary p).mp ne).1 off).2
  exact (ready.no_copy p hz).elim

end TriangleFree.Search.Position
