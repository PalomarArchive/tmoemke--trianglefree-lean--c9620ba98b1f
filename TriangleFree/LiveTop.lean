-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTopRelease

@[expose] public section

/-!
The first expiration reached by the evolving search. Recover the
actual latest contraction and its price path. When its charge alone
expires, resume the very same root search with all targets frozen.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {Z : Assignment n m}

theorem AtExpiry.restart (last : X.AtExpiry a bad V)
    (same : V.SameFaults U) (wit : U.Witnessed) (pos : U.Positive) :
    ∃ b, ∃ h : U.bits b ≠ U.bits (U.L.mate b), U.Eligible b h ∧ X.SameTargets a bad U b h := by
  obtain ⟨Y,b,hy,d,t,seg,Q,prior,_,rfl⟩ := last
  have via : Y.SameTargets b hy (Y.refresh (seg.keep t seg.positive.le le_rfl)) b hy :=
    ⟨fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨b,(same.bad b).mpr hy,⟨⟨wit,?_,?_⟩,.inl pos⟩,(prior.trans via).trans (same.targets hy)⟩
  · intro p mark ne
    have old := (same.marks p).mp ⟨mark,ne⟩
    obtain ⟨root,sel⟩ := Q.faulty p old.1 old.2
    refine ⟨?_,(same.marked p old).1.trans sel⟩
    change Sum.inl p = b ∨ Sum.inl p = U.L.mate b
    rw [(same.fixed b hy).1]
    exact root
  exact fun g hg p hp zero => ((pos p ⟨g,hg,hp⟩).ne' zero).elim

/-- All other zero groups, if present, must come from earlier
insertions. In particular a sole latest expiry restarts the search.
This statement also handles an event with several vanishing fees. -/
theorem Stopped.top (stop : P.Stopped X a bad V) (blank : P.L.groups = ∅) :
    ∃ (B C : Position W D K) (j : ℕ) (T : B.L.Round j) (r : Port n m),
      P.PaidPath B ∧ B.Step T C r ∧ C.Suffix V ∧
      (V.p r = 0 → ∃ U, Released (X := B) T C V U ∧
        (V.Sole T.fresh → ∃ b, ∃ h : U.bits b ≠ U.bits (U.L.mate b),
          U.Eligible b h ∧ X.SameTargets a bad U b h)) ∧
      (V.p r = 0 ∧ V.Sole T.fresh ∨ ∃ g ∈ T.untouched, ∃ p ∈ g, V.p p = 0) := by
  obtain ⟨B,C,j,T,r,Y,b,l,paid,step,suffix,can,walk,ne⟩ := stop.latest blank
  have tail := suffix.follow can walk.trace
  refine ⟨B,C,j,T,r,paid,step,tail,?_,?_⟩
  · intro zero
    obtain ⟨U,restore⟩ := step.release paid.positive suffix can walk ne zero
    exact ⟨U,restore,fun sole => stop.1.last.restart restore.faults restore.witnesses
      (restore.positive.mpr sole)⟩
  by_cases earlier : ∃ g ∈ T.untouched, ∃ p ∈ g, V.p p = 0
  · exact .inr earlier
  have only (g) (hg : g ∈ V.L.groups) (p) (hp : p ∈ g) (zero : V.p p = 0) :
      g = T.fresh := by
    rw [tail.layout,step.layout] at hg
    exact ((T.mem_next step.pos).mp hg).resolve_right (fun h => earlier ⟨g,h,p,hp,zero⟩)
  obtain ⟨g,hg,p,hp,hz⟩ := stop.1.zero
  obtain rfl := only g hg p hp hz
  exact .inl ⟨((V.L.legal_iff.mp V.now.funds.legal).1 _ hg r step.root p hp).trans hz,
    fun h hh diff x hx => (V.now.funds.nonneg x ⟨h,hh,hx⟩).lt_of_ne
      (fun z => diff (only _ hh _ hx z.symm))⟩

/-- Resume an interrupted phase after the latest group alone expires.
The new bounded run either repairs the original disagreement or
identifies another expiration. -/
theorem Released.resume {B C : Position W D K} {T : B.L.Round k}
    (restore : Released (X := B) T C V U) (sole : V.Sole T.fresh)
    (expired : X.Expired a bad V) (ready : X.Ready a bad) (feas : Feasible W D Z) :
    ∃ b, ∃ h : U.bits b ≠ U.bits (U.L.mate b), U.Eligible b h ∧ X.SameTargets a bad U b h ∧
      ∃ (R : Position W D K) (i j : ℕ), U.LiveRun b h R i j ∧ i ≤ n*m ∧
        j ≤ (i+1)*width n m ∧ R.value ≤ V.value ∧
        ((∃ Q, X.Resolved a bad Q ∧ Q.Between ∧ Q.value = R.value) ∨ U.Expired b h R) := by
  obtain ⟨b,h,entry,fixed⟩ := expired.last.restart restore.faults restore.witnesses
    (restore.positive.mpr sole)
  obtain ⟨R,i,j,run⟩ := (PhasePath.start entry).complete feas
  refine ⟨b,h,entry,fixed,R,i,j,run,run.stack.length,run.bound,
    run.descent.1.trans_eq restore.value,(run.close entry.toReady).imp_left ?_⟩
  rintro ⟨Q,_,done,between,eq,_⟩
  exact ⟨Q,done.before fixed ready entry.toReady,between,eq⟩

end TriangleFree.Search.Position
