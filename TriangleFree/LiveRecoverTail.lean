-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverPaid

@[expose] public section

/-!
The obstruction can be chosen along an actual paid continuation.
At the failing insertion there is a nonempty price trace to a positive
position, followed by a paid history containing another insertion.
This excludes arbitrary refreshes and applications of the step rule
without a price trace.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K}

namespace PaidPath

theorem chain (h : P.PaidPath X) (tail : X.PaidPath Z) : P.PaidPath Z := by
  induction tail with
  | start => exact h
  | switch _ act ih => exact .switch ih act
  | move _ tr pos ih => exact .move ih tr pos
  | insert _ step tr pos ih => exact .insert ih step tr pos

theorem stable_suffix (h : X.PaidPath Z) (same : Z.H.card = X.H.card)
    (s : Y.Suffix X) : Y.Suffix Z := by
  induction h with
  | start => exact s
  | switch _ act ih => exact (ih same).switch act
  | move prev tr _ ih =>
    rw [tr.suffix.rows] at same
    exact (ih same).move prev.positive tr
  | insert prev step tr _ =>
    rw [tr.suffix.rows,step.size] at same
    obtain ⟨_,st⟩ := prev.stack
    rw [st.accounting.2] at same
    omega

/-- Only steps with an actual positive continuation and another
insertion later in the history need a reversible-site hypothesis. -/
theorem reversible_tail (hist : P.PaidPath V) (tail : V.PaidPath Z)
    (law : ∀ (X Y : Position W D K) (j : ℕ) (T : X.L.Round j) (r : Port n m)
      (i : ℕ) (U : Position W D K) (k : ℕ), P.PaidPath X → X.Step T Y r →
      Y.Trace U k → 0 < k → U.Positive → U.PaidPath Z → Y.Stack Z i →
      0 < i → X.Reversible T Y Z) :
    ∃ a, P.ReversibleStack Z V a := by
  induction hist with
  | start => exact ⟨_,.start⟩
  | switch prev act ih =>
    obtain ⟨a,prior⟩ := ih ((PaidPath.switch (.start prev.positive prev.witnessed) act).chain tail)
    exact ⟨a,.move prior act⟩
  | move prev tr pos ih =>
    obtain ⟨a,prior⟩ := ih ((PaidPath.move (.start prev.positive prev.witnessed) tr pos).chain tail)
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact ⟨a,.move prior act⟩
  | @insert X Y U j k T r prev step tr pos ih =>
    obtain ⟨a,prior⟩ := ih
      ((PaidPath.insert (.start prev.positive prev.witnessed) step tr pos).chain tail)
    obtain ⟨i,st⟩ := tail.stack
    have rev : X.Reversible T Y Z := by
      by_cases zero : i = 0
      · have same := st.accounting.2
        rw [zero,Nat.add_zero] at same
        obtain ⟨_,_,_,act,rfl,path⟩ := tail.stable_suffix same tr.suffix
        exact step.reversible act path tail.positive
      have ne : 0 < k := by
        by_contra! h
        obtain rfl := tr.zero (Nat.eq_zero_of_le_zero h)
        exact (pos r ⟨_,step.fresh_group,step.root⟩).ne (step.prices.fresh _ step.root).symm
      have link : Y.Stack U 0 := tr.stack .start
      exact law X Y j T r i U k prev step tr ne pos tail (by simpa using link.append st)
        (Nat.pos_of_ne_zero zero)
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact ⟨a+1,.move (.push prior step rev) act⟩

theorem recover_or_tail (hist : P.PaidPath Z) (agree : Z.Aligned)
    (empty : P.H = ∅) (idProj : ∀ V, P.B.project V = V) (wire : P.L.wire = W.rev) :
    (∃ V, Z.B.project V = Z.A ∧ Feasible W D V ∧ Z.value = eval V K ∧ Dual.Exact W D K Z.H V) ∨
    ∃ (X Y : Position W D K) (j : ℕ) (T : X.L.Round j) (r : Port n m)
      (i : ℕ) (U : Position W D K) (k : ℕ),
      P.PaidPath X ∧ X.Step T Y r ∧ Y.Trace U k ∧ 0 < k ∧ U.Positive ∧ U.PaidPath Z ∧
        Y.Stack Z i ∧ 0 < i ∧ ¬X.Reversible T Y Z := by
  by_cases law : ∀ (X Y : Position W D K) (j : ℕ) (T : X.L.Round j) (r : Port n m)
      (i : ℕ) (U : Position W D K) (k : ℕ), P.PaidPath X → X.Step T Y r →
      Y.Trace U k → 0 < k → U.Positive → U.PaidPath Z → Y.Stack Z i →
      0 < i → X.Reversible T Y Z
  · obtain ⟨i,st⟩ := hist.reversible_tail (.start hist.positive hist.witnessed) law
    exact .inl (st.exact agree empty idProj wire)
  push Not at law
  exact .inr law

end PaidPath
end TriangleFree.Search.Position
