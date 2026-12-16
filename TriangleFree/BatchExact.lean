-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchFailure
public import TriangleFree.BatchGlobal

@[expose] public section

/-!
The only missing input to this route to the laminar dual is the
static reordering at a stopped event. Both the cap and the segment
bound are conclusions. The last two theorems give the precise
quantifiers on perturbations in both directions.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P : Position W D K} {Z : Assignment n m} {F : Table n m ℚ}

namespace Position

theorem replay_search (feas : Feasible W D Z) (blank : P.Blank) (mid : P.Between) :
    (∃ X j l i k A, Iterations P.Supported P X j l i k ∧
      k ≤ (n*m/2)*(n*m+1)*(n*m+1)*width n m ∧ X.Aligned ∧
      Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A) ∨ P.UnresolvedOrder := by
  by_cases block : P.UnresolvedOrder
  · exact .inr block
  have start : P.Supported P P.H := ⟨.start,.initial blank.bare⟩
  obtain ⟨X,j,l,i,k,past,agree⟩ := (local_of_order block).solve feas start mid
  obtain ⟨valid,between,_⟩ := past.state
  obtain ⟨_,replay⟩ := valid.2.2.2.2
  obtain ⟨A,_,good,eq,dual⟩ := replay.exact between.1 agree
  exact .inl ⟨X,j,l,i,k,A,past,past.segments (fun _ h => h.2.stacked),agree,good,eq,dual⟩

theorem gap_order (feas : Feasible W D Z) (blank : P.Blank) (mid : P.Between)
    (gap : GapAt W D K) : P.UnresolvedOrder := by
  rcases replay_search feas blank mid with ⟨X,_,_,_,_,A,_,_,_,good,eq,_⟩ | fail
  · exact ((X.gap gap good).ne eq.symm).elim
  exact fail

end Position

theorem necessary_order (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z)
    (fails : ¬∃ R A, Dual.Exact W D F R A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, IndependentOn Finset.univ d →
      Close D (liftTable ℝ F) (perturb F d) ε →
      GapAt W D (perturb F d) ∧
      (∃ P : Position W D (perturb F d), P.Blank ∧ P.Between) ∧
      ∀ P : Position W D (perturb F d), P.Blank → P.Between →
        P.PrefixStop ∧ P.UnresolvedOrder := by
  obtain ⟨ε,pos,h⟩ := necessary exchange feas fails
  refine ⟨ε,pos,fun d ind close => ?_⟩
  have gap := (h d ind close).1
  refine ⟨gap,Position.initial_position exchange feas ind,fun P blank mid => ⟨?_,
    Position.gap_order feas blank mid gap⟩⟩
  rcases Position.prefix_search feas blank mid with ⟨X,_,_,_,_,A,_,_,_,good,eq,_⟩ | inv
  · exact ((X.gap gap good).ne eq.symm).elim
  exact inv

theorem exact_of_static_cuts (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z)
    (cuts : ∀ ε : ℝ, 0 < ε → ∃ d, IndependentOn Finset.univ d ∧
      Close D (liftTable ℝ F) (perturb F d) ε ∧
      ∃ P : Position W D (perturb F d), P.Blank ∧ P.Between ∧
        ∀ X V R a bad i k, P.Supported X R → X.Positive → X.Eligible a bad →
          X.Reserve a bad R → X.LiveRun a bad V i k → X.Stopped X a bad V →
          ¬P.NoStaticCut V) :
    ∃ R A, Dual.Exact W D F R A := by
  by_contra fails
  obtain ⟨ε,pos,all⟩ := necessary_order exchange feas fails
  obtain ⟨d,ind,close,P,blank,mid,yes⟩ := cuts ε pos
  obtain ⟨X,V,R,a,bad,i,k,valid,paid,ok,pool,run,stop,_,no,_⟩ :=
    ((all d ind close).2.2 P blank mid).2
  exact yes X V R a bad i k valid paid ok pool run stop no

end TriangleFree.Search
