-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ZeroTransport
public import TriangleFree.Entry
public import TriangleFree.EntryPrice
public import TriangleFree.EntryCycle
public import TriangleFree.Obstruction

@[expose] public section

/-!
Resume both alternatives of the first paid search. The second cycle is
actually contracted. Its predecessor, row and unchanged bound remain
available from the step witness.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {W : Wires n m} {F : Table n m ℚ}
    {d : Port n m → ℝ} {K : Table n m ℝ} {Z : Assignment n m}

def Position.Resumed (X : Position W S K) : Prop :=
  X.Witnessed ∧ ((X.Ordinary ∧ X.H.card = 1) ∨
  (X.Fresh ∧ X.H.card = 2 ∧
    ∃ (Y : Position W S K) (j : ℕ) (T : Y.L.Round j) (r : Port n m),
      Y.Positive ∧ Y.H.card = 1 ∧ Y.Step T X r))

theorem Continuation.resume (Q : Continuation W S F d) (ind : IndependentOn Finset.univ d) :
    ∃ X : Position W S (perturb F d), X.Resumed := by
  obtain ⟨B⟩ := Q.B.entry rfl ind Q.anti
  have act := Q.B.positive_funds Q.paid
  have live := Q.B.live_positive Q.paid
  have witness : ∀ p : Port n m, Q.B.layout.marked p →
      ∃ U, MaxWord (Q.B.dom p.1) (Q.B.adjusted Q.σ Q.fee p.1) U ∧ U p.2 = false := by
    intro p hp
    obtain ⟨i,rfl⟩ := (Q.B.layout_mark p).mp hp
    exact ⟨_,Q.paid.keep _,Q.B.zero i⟩
  rcases Q.next with ⟨Y,hy,dis⟩ | cyc
  · obtain ⟨U,peak,single,fault⟩ :=
      Q.B.restart (priced_perturb F d Q.π) Q.paid hy dis
    let c := fun p : Port n m => U p.1 p.2
    let X : Position W S (perturb F d) := ⟨_,_,_,_,B,_,U,c,act,peak,single⟩
    exact ⟨X,X.witnessed_of_zero witness,.inl ⟨⟨live,fun _ _ => rfl,fault⟩,Finset.card_singleton _⟩⟩
  obtain ⟨N⟩ := cyc
  let Y : Position W S (perturb F d) :=
    ⟨_,_,_,_,B,_,N.U,N.choice,act,N.peak,N.single⟩
  obtain ⟨k,T,pos,last,turns,surv⟩ := N.loop
  obtain ⟨r,hr⟩ := T.fresh_nonempty pos
  obtain ⟨X,step⟩ := Y.contract T ⟨pos,last,turns,surv⟩ r hr
  have size : Y.H.card = 1 := Finset.card_singleton _
  exact ⟨X,step.witnessed (Y.witnessed_of_zero witness),
    .inr ⟨step.fresh live,by rw [step.size,size],Y,k,T,r,live,size,step⟩⟩

theorem search_position (exchange : ∀ v, Exchange (S v) (F v)) (feas : Feasible W S Z)
    (ind : IndependentOn Finset.univ d) :
    Nonempty (Terminal W S (perturb F d)) ∨
      ∃ X : Position W S (perturb F d), X.Resumed := by
  rcases first_stage exchange feas ind with term | cont
  · exact .inl term
  obtain ⟨Q⟩ := cont
  exact .inr (Q.resume ind)

theorem Position.gap (X : Position W S K) (gap : GapAt W S K) (feas : Feasible W S Z) :
    eval Z K < X.value := by
  obtain ⟨_,law,lt⟩ := gap _ X.valid Z feas
  exact lt.trans_le (X.bound law)

/-- In a counterexample every resumed bound is strictly above the
value of every feasible assignment at the chosen perturbation. -/
theorem necessary_position (exchange : ∀ v, Exchange (S v) (F v))
    (feas : Feasible W S Z) (fails : ¬∃ R A, Dual.Exact W S F R A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, IndependentOn Finset.univ d →
      Close S (liftTable ℝ F) (perturb F d) ε →
      GapAt W S (perturb F d) ∧ ∃ X : Position W S (perturb F d), X.Resumed ∧
        ∀ Y, Feasible W S Y → eval Y (perturb F d) < X.value := by
  obtain ⟨ε,pos,h⟩ := necessary exchange feas fails
  refine ⟨ε,pos,fun d ind close => ?_⟩
  obtain ⟨gap,⟨Q⟩⟩ := h d ind close
  obtain ⟨X,hX⟩ := Q.resume ind
  exact ⟨gap,X,hX,fun _ => X.gap gap⟩

end TriangleFree.Search
