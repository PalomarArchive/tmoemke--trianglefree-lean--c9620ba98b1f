-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRank

@[expose] public section

/-!
A guided trace records the direction at each step. This makes the
unit speed bounds and the zero derivatives at fixed targets available
for every alternate maximizing assignment.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {Z : Assignment n m}

inductive Guided (X : Position W D K) (a : Port n m ⊕ Port n m) :
    Position W D K → ℕ → Prop
  | start : Guided X a X 0
  | extend {V : Position W D K} {i : ℕ} {hv : V.bits a ≠ V.bits (V.L.mate a)}
      {t : ℝ} (prev : Guided X a V i) (positive : i ≠ 0 → V.Positive)
      (Q : V.Quiet a hv) (seg : V.LiveSegment (Q.speed Q.down) t) :
      Guided X a (V.refresh (seg.keep t seg.positive.le le_rfl)) (i+1)

theorem Guided.trace (walk : X.Guided a Y k) : X.Trace Y k := by
  induction walk with
  | start => exact .start
  | extend _ pos _ seg ih => exact .extend ih pos seg

/-- Count actual price segments up to the first structural event,
including the last segment if it ends in a vanishing charge. -/
theorem Ready.guided (ready : X.Ready a bad) (feas : Feasible W D Z) :
    ∃ Y k, X.Trace Y k ∧ Y.Witnessed ∧ (k ≠ 0 → X.Quiet a bad) ∧ X.Outcome a Y k ∧
      k ≤ (2*(n*m)+1)*(n*m+1) ∧ X.Guided a Y k := by
  have iter (l : ℕ) (Z : Position W D K) (i : ℕ) (hz : Z.bits a ≠ Z.bits (Z.L.mate a))
      (walk : X.Guided a Z i) (rz : Z.Ready a hz) (pos : i ≠ 0 → Z.Positive)
      (bound : ∀ Q : Z.Quiet a hz, Q.rank < l) :
      ∃ Y k, X.Guided a Y k ∧ k ≤ i + l ∧ X.Outcome a Y k := by
    induction l generalizing Z i with
    | zero =>
      have stop : ¬Z.Quiet a hz := fun Q => (Nat.not_lt_zero _) (bound Q)
      exact ⟨Z,i,walk,le_rfl,.inl ⟨hz,rz,pos,Z.at_event rz stop⟩⟩
    | succ l ih =>
      by_cases q : Z.Quiet a hz
      · obtain ⟨t,seg⟩ := Z.first_live_event (q.direction q.down q.done) feas
        have next := walk.extend pos q seg
        by_cases vanish : Z.Vanishing (q.speed q.down) t
        · exact ⟨_,_,next,by omega,.inr ⟨Z,i,hz,_,t,seg,walk.trace,q,vanish,rfl,rfl⟩⟩
        obtain ⟨ready',positive⟩ := Z.next_ready rz seg vanish
        obtain ⟨Y,k,tr',le,done⟩ := ih (Z.refresh (seg.keep t seg.positive.le le_rfl)) (i+1) hz next ready' (fun _ => positive)
          (fun q' => (q.drop seg q').trans_le (Nat.le_of_lt_succ (bound q)))
        exact ⟨Y,k,tr',by omega,done⟩
      exact ⟨Z,i,walk,Nat.le_add_right _ _,.inl ⟨hz,rz,pos,Z.at_event rz q⟩⟩
  by_cases q : X.Quiet a bad
  · obtain ⟨Y,k,walk,le,done⟩ := iter (q.rank + 1) X 0 bad .start ready
      (fun h => (h rfl).elim) (fun _ => Nat.lt_succ_self _)
    rw [zero_add] at le
    exact ⟨Y,k,walk.trace,walk.trace.witnessed ready.witnesses,fun _ => q,done,
      le.trans q.rank_bound,walk⟩
  exact ⟨X,0,.start,ready.witnesses,fun h => (h rfl).elim,
    .inl ⟨bad,ready,fun h => (h rfl).elim,X.at_event ready q⟩,Nat.zero_le _,.start⟩

theorem Ready.bounded (ready : X.Ready a bad) (feas : Feasible W D Z) :
    ∃ Y k, X.Trace Y k ∧ Y.Witnessed ∧ (k ≠ 0 → X.Quiet a bad) ∧
      X.Outcome a Y k ∧ k ≤ (2*(n*m)+1)*(n*m+1) := by
  obtain ⟨Y,k,tr,wit,q,out,le,_⟩ := ready.guided feas
  exact ⟨Y,k,tr,wit,q,out,le⟩

end TriangleFree.Search.Position
