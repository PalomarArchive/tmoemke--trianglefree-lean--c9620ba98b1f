-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveSeries
public import TriangleFree.LiveRecoverWidth
public import TriangleFree.Resume

@[expose] public section

/-!
Test a proposed counterexample at every sufficiently small independent
perturbation. It has to reach an expiration with at least two rows,
or a blocked gate visited by two distinct paid rounds. In the latter
case both rounds occur in a single paid history.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P Q : Position W D K} {Z : Assignment n m} {F : Table n m ℚ}

namespace Position

def Obstructed (Q X : Position W D K) :=
  ∃ (B C : Position W D K) (j : ℕ) (T : B.L.Round j) (r : Port n m)
    (U : Position W D K) (k : ℕ) (v : Fin n),
    Q.PaidPath B ∧ B.Step T C r ∧ C.Trace U k ∧ 0 < k ∧ U.Positive ∧
    C.Stack X (X.H.card - C.H.card) ∧ C.H.card < X.H.card ∧
    B.BlockedAt T C X v ∧ U.Revisits X v ∧ 4 ≤ m

theorem PaidPath.duality (path : Q.PaidPath X) (base : Q.Bare) (agree : X.Aligned) :
    (∃ A, X.B.project A = X.A ∧ Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A) ∨
    (2 ≤ X.H.card ∧ Q.Obstructed X) := by
  rcases path.recover_or_tail agree base.empty base.identity base.wire with ok |
      ⟨B,C,j,T,r,i,U,k,prev,step,tr,ne,pos,hist,st,lt,fail⟩
  · exact .inl ok
  have count := st.accounting.2
  have size := step.size
  obtain ⟨v,blocked,vis⟩ := step.revisit tr pos hist fail
  refine .inr ⟨by omega,B,C,j,T,r,U,k,v,prev,step,tr,ne,pos,?_,by omega,blocked,vis,blocked.width step tr pos hist⟩
  rwa [show X.H.card - C.H.card = i by omega]

theorem PaidPath.exact_small_arity (path : Q.PaidPath X) (base : Q.Bare)
    (agree : X.Aligned) (small : m ≤ 3) :
    ∃ A, X.B.project A = X.A ∧ Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A := by
  rcases path.duality base agree with ok | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,wide⟩
  · exact ok
  omega

/-- Every series, including its runs before a complete release, starts
from a blank system at zero prices. The cap bounds are on actual runs. -/
theorem first_obstruction (feas : Feasible W D Z) (blank : P.Blank) (mid : P.Between)
    (gap : GapAt W D K) :
    ∃ Q X j i, P.Series Q X j i ∧ X.defects.card + 2*j ≤ P.defects.card ∧
      j ≤ i ∧ i ≤ 2*j ∧ X.value ≤ P.value ∧
      (Q.DeepStop X ∨ (X.Aligned ∧ 2 ≤ X.H.card ∧ Q.Obstructed X)) := by
  obtain ⟨Q,X,j,i,h,last⟩ := (Series.start blank mid).search feas
  obtain ⟨base,path,_,cost,save,lo,hi⟩ := h.state
  refine ⟨Q,X,j,i,h,save,lo,hi,cost,?_⟩
  rcases last with agree | stop
  · rcases path.duality base agree with ⟨A,_,good,eq,_⟩ | obstruction
    · exact ((X.gap gap good).ne eq.symm).elim
    exact .inr ⟨agree,obstruction⟩
  exact .inl stop

end Position

theorem necessary_live (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z)
    (fails : ¬∃ R A, Dual.Exact W D F R A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, IndependentOn Finset.univ d →
      Close D (liftTable ℝ F) (perturb F d) ε →
      GapAt W D (perturb F d) ∧ ∃ P : Position W D (perturb F d), P.Blank ∧ P.Between ∧
        ∃ Q X j i, P.Series Q X j i ∧ i ≤ n*m ∧
          (Q.DeepStop X ∨ (X.Aligned ∧ 2 ≤ X.H.card ∧ Q.Obstructed X)) := by
  obtain ⟨ε,pos,h⟩ := necessary exchange feas fails
  refine ⟨ε,pos,fun d ind close => ?_⟩
  have gap := (h d ind close).1
  obtain ⟨P,blank,mid⟩ := Position.initial_position exchange feas ind
  obtain ⟨Q,X,j,i,s,save,_,hi,_,stop⟩ := Position.first_obstruction feas blank mid gap
  have size : P.defects.card ≤ n*m := by simpa [Dual.Port] using Finset.card_le_univ P.defects
  exact ⟨gap,P,blank,mid,Q,X,j,i,s,by omega,stop⟩

end TriangleFree.Search
