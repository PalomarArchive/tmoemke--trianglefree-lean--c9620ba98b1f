-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveOpening
public import TriangleFree.Slack
public import TriangleFree.Resume

@[expose] public section

/-!
Global progress from local restoration. The invariants and openings
are hypotheses. The number of phases and of all their price searches
is a conclusion. The rational limit does not require the numerical
bound on the size of the stored row family to be polynomial.
-/
namespace TriangleFree.Search
open TriangleFree.Dual
open scoped Classical

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P : Position W D K} {Z : Assignment n m} {F : Table n m ℚ}

namespace Position

inductive Iterations (ok : Position W D K → Family n m → Prop) (P : Position W D K) :
    Position W D K → ℕ → ℕ → ℕ → ℕ → Prop
  | start (valid : ok P P.H) (mid : P.Between) : Iterations ok P P 0 0 0 0
  | step {X Y : Position W D K} {p : Port n m} {j l i k s t u : ℕ}
      {bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p))}
      (past : Iterations ok P X j l i k) (fault : p ∈ X.defects) (entry : X.Eligible (.inl p) bad)
      (repair : X.Repairs (.inl p) bad X.H Y s t u) (valid : ok Y Y.H) :
      Iterations ok P Y (j+1) (l+s) (i+t) (k+u)

variable {ok : Position W D K → Family n m → Prop}

theorem Iterations.state (hist : Iterations ok P X j l i k) :
    ok X X.H ∧ X.Between ∧ X.value ≤ P.value ∧ X.defects.card + 2*j ≤ P.defects.card := by
  induction hist with
  | start valid mid => exact ⟨valid,mid,le_rfl,by simp⟩
  | step _ fault entry repair valid ih =>
    obtain ⟨fixed,mid,cost,_⟩ := repair.result entry.toReady (reserve_initial _ _ _)
    have save := fixed.saves fault entry.toReady
    have := ih.2.2.2
    exact ⟨valid,mid,cost.trans ih.2.2.1,by omega⟩

theorem Iterations.bound (hist : Iterations ok P X j l i k) {c : ℕ}
    (size : ∀ V, ok V V.H → V.H.card ≤ c) :
    2*j ≤ n*m ∧ l ≤ j*(c+1) ∧ i ≤ l*(n*m) ∧ k ≤ (i+l)*width n m := by
  have work := hist.state.2.2.2
  have ports : P.defects.card ≤ n*m := by simpa [Dual.Port] using Finset.card_le_univ P.defects
  refine ⟨by omega,?_⟩
  clear work ports
  induction hist with
  | start => simp
  | @step X Y p j l i k s t u bad past fault entry repair valid ih =>
    obtain ⟨_,_,_,runs,ins,seg⟩ := repair.result entry.toReady (reserve_initial _ _ _)
    have card := size X past.state.1
    refine ⟨?_,?_,?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add ih.1 (runs.trans (Nat.add_le_add_right card _))
    · rw [Nat.add_mul]
      exact Nat.add_le_add ih.2.1 ins
    rw [show i+t+(l+s) = i+l+(t+s) by omega,Nat.add_mul]
    exact Nat.add_le_add ih.2.2 seg

theorem LocalRules.solve (rules : LocalRules ok) (feas : Feasible W D Z)
    (valid : ok P P.H) (mid : P.Between) :
    ∃ V j l i k, Iterations ok P V j l i k ∧ V.Aligned := by
  suffices ∀ f : ℕ, ∀ {V : Position W D K} {j l i k : ℕ}, Iterations ok P V j l i k →
      V.defects.card < f → ∃ Y r s t u, Iterations ok P Y r s t u ∧ Y.Aligned from
    this _ (.start valid mid) (Nat.lt_succ_self _)
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro V j l i k past le
    obtain ⟨good,between,_⟩ := past.state
    rcases Finset.eq_empty_or_nonempty V.defects with e | ⟨p,hp⟩
    · exact ⟨_,_,_,_,_,past,between.done e⟩
    obtain ⟨bad,entry⟩ := between.start hp
    obtain ⟨Y,s,t,u,repair,next⟩ := rules.repair feas good between.1 entry (reserve_initial _ _ _)
    have save := (repair.result entry.toReady (reserve_initial _ _ _)).1.saves hp entry.toReady
    exact ih (.step past hp entry repair next) (by omega)

end Position

/-- Sufficient local hypotheses for the rational theorem. Only an
aligned position reached by the iterations has to be decoded. -/
theorem exact_of_local_restoration (exchange : ∀ v, Exchange (D v) (F v))
    (feas : Feasible W D Z)
    (restore : ∀ d, IndependentOn Finset.univ d → ∀ P : Position W D (perturb F d),
      P.Blank → P.Between →
      ∃ ok, Position.LocalRules ok ∧ ok P P.H ∧
        ∀ V j l i k, Position.Iterations ok P V j l i k → V.Aligned →
          ∃ A, Feasible W D A ∧ V.value = eval A (perturb F d)) :
    ∃ R A, Dual.Exact W D F R A := by
  by_contra fails
  obtain ⟨ε,pos,h⟩ := necessary exchange feas fails
  obtain ⟨d,ind,small,_⟩ := generic_perturbations D F pos
  obtain ⟨P,blank,mid⟩ := Position.initial_position exchange feas ind
  obtain ⟨ok,rules,start,decode⟩ := restore d ind P blank mid
  obtain ⟨V,j,l,i,k,hist,agree⟩ := rules.solve feas start mid
  obtain ⟨A,good,eq⟩ := decode V j l i k hist agree
  exact (V.gap (h d ind small).1 good).ne eq.symm

end TriangleFree.Search
