-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchPhase

@[expose] public section

/-!
For any feasible rational instance the search either certifies a
generic perturbation or reaches an out-of-order expiration for
which even a change of prefix witness cannot supply the opening.
The segment count includes the unfinished phase in the latter case.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P : Position W D K} {Z : Assignment n m} {F : Table n m ℚ}

namespace Position

def PrefixStop (P : Position W D K) :=
  ∃ (X B V : Position W D K) (j l i k : ℕ) (p : Port n m)
    (bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p))) (r s t : ℕ),
    Iterations P.Backed P X j l i k ∧ p ∈ X.defects ∧ X.Eligible (.inl p) bad ∧
    P.PartialPhase X (.inl p) bad B V r s t ∧
    P.Stuck B V ∧ V.value ≤ P.value ∧ 2*(j+1) ≤ n*m ∧
    l+r ≤ (j+1)*(n*m+1) ∧ i+s ≤ (l+r)*(n*m) ∧
    k+t ≤ (n*m/2)*(n*m+1)*(n*m+1)*width n m

theorem Iterations.prefix_stop {p : Port n m} {B V : Position W D K} {r s t : ℕ}
    {bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p))}
    (past : Iterations P.Backed P X j l i k) (fault : p ∈ X.defects)
    (entry : X.Eligible (.inl p) bad) (last : P.PartialPhase X (.inl p) bad B V r s t) :
    P.PrefixStop := by
  obtain ⟨stuck,cost,le,ins,seg⟩ := last.result
  obtain ⟨valid,_,old,save⟩ := past.state
  have two : 2 ≤ X.defects.card := by
    have ne : p ≠ X.L.wire p := fun e => (mem_defects.mp fault) (by rw [← e])
    have mem : X.L.wire p ∈ X.defects := mem_defects.mpr (by
      rw [X.L.inv]; exact Ne.symm (mem_defects.mp fault))
    exact (by simp [ne] : ({p,X.L.wire p} : Finset _).card = 2) ▸
      Finset.card_le_card (show ({p,X.L.wire p} : Finset _) ⊆ X.defects from
        Finset.insert_subset_iff.mpr ⟨fault,Finset.singleton_subset_iff.mpr mem⟩)
  have size : P.defects.card ≤ n*m := by simpa [Dual.Port] using Finset.card_le_univ P.defects
  obtain ⟨_,runs,count,steps⟩ := past.bound (fun _ h => h.stacked.bound)
  have all : l+r ≤ (j+1)*(n*m+1) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add runs (le.trans (Nat.add_le_add_right valid.stacked.bound _))
  have both : i+s ≤ (l+r)*(n*m) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add count ins
  refine ⟨X,B,V,j,l,i,k,p,bad,r,s,t,past,fault,entry,last,stuck,cost.trans old,
    by omega,all,both,?_⟩
  apply (Nat.add_le_add steps seg).trans
  rw [← Nat.add_mul,show i+l+(s+r) = i+s+(l+r) by omega]
  apply Nat.mul_le_mul_right
  have max : j+1 ≤ n*m/2 := by omega
  have bound := Nat.mul_le_mul_right (n*m+1) (all.trans (Nat.mul_le_mul_right (n*m+1) max))
  rw [Nat.mul_succ (l+r)] at bound
  exact (Nat.add_le_add_right both (l+r)).trans bound

theorem prefix_search (feas : Feasible W D Z) (blank : P.Blank) (mid : P.Between) :
    (∃ X j l i k A, Iterations P.Backed P X j l i k ∧
      k ≤ (n*m/2)*(n*m+1)*(n*m+1)*width n m ∧ X.Aligned ∧
      Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A) ∨ P.PrefixStop := by
  have start : P.Backed P P.H := ⟨by simp [FundedRows,blank.empty],_,.start blank.bare⟩
  by_cases fail : P.PrefixStop
  · exact .inr fail
  left
  suffices ∀ f : ℕ, ∀ {V : Position W D K} {j l i k : ℕ}, Iterations P.Backed P V j l i k →
      V.defects.card < f → ∃ Y r s t u, Iterations P.Backed P Y r s t u ∧ Y.Aligned by
    obtain ⟨Y,j,l,i,k,past,agree⟩ := this _ (.start start mid) (Nat.lt_succ_self _)
    obtain ⟨valid,between,_⟩ := past.state
    obtain ⟨_,t,hist⟩ := valid
    obtain ⟨A,_,good,eq,dual⟩ := hist.gates.exact hist.base hist.track between.1 agree
    exact ⟨Y,j,l,i,k,A,past,past.segments (fun _ h => h.stacked),agree,good,eq,dual⟩
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro V j l i k past le
    obtain ⟨valid,between,_⟩ := past.state
    rcases Finset.eq_empty_or_nonempty V.defects with e | ⟨p,hp⟩
    · exact ⟨_,_,_,_,_,past,between.done e⟩
    obtain ⟨bad,entry⟩ := between.start hp
    rcases valid.phase feas between.1 entry with ⟨Y,r,s,t,repair,next⟩ | ⟨B,U,r,s,t,last⟩
    · have save := (repair.result entry.toReady (reserve_initial _ _ _)).1.saves hp entry.toReady
      exact ih (.step past hp entry repair next) (by omega)
    exact (fail (past.prefix_stop hp entry last)).elim

end Position

theorem necessary_crossing (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z)
    (fails : ¬∃ R A, Dual.Exact W D F R A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, IndependentOn Finset.univ d →
      Close D (liftTable ℝ F) (perturb F d) ε →
      GapAt W D (perturb F d) ∧ ∃ P : Position W D (perturb F d), P.Blank ∧ P.Between ∧
        P.PrefixStop := by
  obtain ⟨ε,pos,h⟩ := necessary exchange feas fails
  refine ⟨ε,pos,fun d ind close => ?_⟩
  have gap := (h d ind close).1
  obtain ⟨P,blank,mid⟩ := Position.initial_position exchange feas ind
  refine ⟨gap,P,blank,mid,?_⟩
  rcases Position.prefix_search feas blank mid with ⟨X,_,_,_,_,A,_,_,_,good,eq,_⟩ | inv
  · exact ((X.gap gap good).ne eq.symm).elim
  exact inv

end TriangleFree.Search
