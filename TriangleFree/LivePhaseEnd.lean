-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePhasePath
public import TriangleFree.LiveHitUndo

@[expose] public section

/-!
The endpoint of a search between expansions. Agreement of all
center marks lets the next search choose any remaining ordinary
disagreement. In the immediate-hit case the last zero-price insertion
can first be undone on its predecessor layout.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {A : Assignment n m} {c : Port n m → Bool}

theorem Ready.resolved (ready : X.Ready a bad) (act : Active X.L X.S X.G X.p A c)
    (faults : ∀ z, directions A c z ≠ directions A c (X.L.mate z) → (X.net a bad).Target z) :
    (∀ p : Port n m, X.L.marked p → A p.1 p.2 = c p) ∧
    ∀ p : Port n m, A p.1 p.2 ≠ A (X.L.wire p).1 (X.L.wire p).2 ↔
      (X.refresh act).bits (.inl p) ≠ (X.refresh act).bits (X.L.mate (.inl p)) := by
  have agree (p : Port n m) (hp : X.L.marked p) : A p.1 p.2 = c p := by
    by_contra ne
    apply ready.others p hp
    apply faults
    rw [X.real_mate hp]
    exact ne
  refine ⟨agree,fun p => ?_⟩
  by_cases hp : X.L.marked p
  · rw [X.L.marked_fixed hp,X.real_mate hp]
    exact iff_of_false (fun h => h rfl) (fun h => h (agree p hp))
  rw [Layout.mate,ite_eq_right hp]
  rfl

theorem Ready.resolved_free (ready : X.Ready a bad) (act : Active X.L X.S X.G X.p A c)
    (frozen : ∀ z, (X.net a bad).Target z → directions A c z = X.bits z)
    (free : ∀ z, directions A c z ≠ directions A c (X.L.mate z) ↔ (X.net a bad).Target z) :
    X.Resolved a bad (X.refresh act) := by
  obtain ⟨agree,eq⟩ := ready.resolved act (fun z => (free z).mp)
  have old := fun p => (eq p).trans (free _)
  exact ⟨agree,.inl old,fun p hp => frozen _ ((old p).mp hp)⟩

theorem Ready.resolved_hit (ready : X.Ready a bad)
    (hit : (X.net a bad).Hit) (clear : ¬ (X.net a bad).Collision) :
    ∃ A c, ∃ act : Active X.L X.S X.G X.p A c, X.Resolved a bad (X.refresh act) := by
  obtain ⟨A,c,act,t,target,exactly,_,_,keep⟩ := X.live_hit_full hit clear
  rcases t with p | p
  · have old (z) (hz : (X.refresh act).bits z ≠ (X.refresh act).bits (X.L.mate z)) :
        (X.net a bad).Target z := ⟨((exactly z).mp hz).1,((exactly z).mp hz).2.1⟩
    obtain ⟨agree,eq⟩ := ready.resolved act old
    refine ⟨A,c,act,agree,.inr ⟨p,target,fun q => ?_⟩,fun q hq => ?_⟩
    · have h := (eq q).trans (exactly _)
      rw [ready.plain target] at h
      simpa only [Network.Target,and_assoc,ne_eq,Sum.inl.injEq] using! h
    obtain ⟨h,no,ne,_⟩ := (exactly _).mp ((eq q).mp hq)
    exact keep _ h no ne
  exact (ready.no_copy p target).elim

/-- A positive successor, possibly after reversing an immediate hit.
In the second case the actual predecessor and its refresh are retained. -/
def RepairedAt (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (Y : Position W D K) : Prop :=
  X.Resolved a bad Y ∧ (Y.Positive ∨
    ∃ (P V : Position W D K) (j : ℕ) (T : P.L.Round j) (r : Port n m),
      ∃ (step : P.Step T V r), P.Positive ∧ P.Witnessed ∧
      (V.net (.inl r) step.fresh_bad).Hit ∧ V.value = Y.value ∧
      X.SameTargets a bad V (.inl r) step.fresh_bad ∧
      ∃ A c, ∃ act : Active V.L V.S V.G V.p A c, Y = V.refresh act)

/-- The last positive side of an expiration, with all targets available. -/
def AtExpiry (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (Y : Position W D K) : Prop :=
  ∃ (V : Position W D K) (b : Port n m ⊕ Port n m)
      (h : V.bits b ≠ V.bits (V.L.mate b)) (d : Port n m → ℝ) (t : ℝ)
      (seg : V.LiveSegment d t),
    V.Quiet b h ∧ X.SameTargets a bad V b h ∧ V.Vanishing d t ∧
    Y = V.refresh (seg.keep t seg.positive.le le_rfl)

def PhaseEnd (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (Y : Position W D K) : Prop :=
  X.RepairedAt a bad Y ∨ X.AtExpiry a bad Y

theorem Eligible.repaired (h : Y.Eligible b hy)
    (ready : X.Ready a bad) (same : X.SameTargets a bad Y b hy)
    (act : Active Y.L Y.S Y.G Y.p A c) (repair : Y.Resolved b hy (Y.refresh act))
    (hit : Y.Positive ∨ (Y.net b hy).Hit) :
    X.RepairedAt a bad (Y.refresh act) := by
  refine ⟨repair.before same ready h.toReady,?_⟩
  by_cases pos : Y.Positive
  · exact .inl pos
  obtain ⟨P,j,T,r,prev,step,rfl⟩ := h.entry.resolve_left pos
  exact .inr ⟨P,Y,j,T,r,step,prev,step.parent_witnessed h.witnesses,hit.resolve_left pos,
    (Y.stable_switch act).1.symm,same,A,c,act,rfl⟩

/-- After resolving the current root there is a positive position at
the same bound. Its only possible faults are ordinary targets. -/
theorem RepairedAt.close (rep : X.RepairedAt a bad Y) (ready : X.Ready a bad)
    (wit : Y.Witnessed) :
    ∃ U, X.Resolved a bad U ∧ U.Positive ∧ U.Witnessed ∧ U.value = Y.value ∧
      (U = Y ∨ U.H.card + 1 = Y.H.card) := by
  obtain ⟨resolved,pos | ⟨P,V,j,T,r,step,positive,witness,hit,val,same,A,c,act,rfl⟩⟩ := rep
  · exact ⟨Y,resolved,pos,wit,rfl,.inl rfl⟩
  obtain ⟨A',c',act',t,ht,agree,exactly,keep,eq,transfer⟩ := step.undo_hit hit
  have curr := step.ready positive wit
  have done : V.Resolved (.inl r) step.fresh_bad (P.refresh act') := by
    refine ⟨agree,.inr ⟨t,(step.insertion_targets t).mpr ht,fun p => ?_⟩,keep⟩
    rw [step.insertion_targets]
    exact exactly p
  exact ⟨P.refresh act',done.before same ready curr,positive,transfer witness,
    eq.trans val,.inr step.size.symm⟩

theorem PhaseEnd.close (h : X.PhaseEnd a bad Y) (ready : X.Ready a bad)
    (wit : Y.Witnessed) :
    (∃ U, X.Resolved a bad U ∧ U.Positive ∧ U.Witnessed ∧ U.value = Y.value ∧
      (U = Y ∨ U.H.card + 1 = Y.H.card)) ∨ X.AtExpiry a bad Y :=
  h.imp_left fun rep => rep.close ready wit

end TriangleFree.Search.Position
