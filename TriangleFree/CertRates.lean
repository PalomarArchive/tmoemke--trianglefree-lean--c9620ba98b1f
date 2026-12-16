-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertRateSolve
public import TriangleFree.CertRateSum

@[expose] public section

/-!
Rational upper bounds on all admissible distributions yield rational
wire prices, gate caps and nonnegative fees. Restricting the laminar
family to its tight rows suffices. The construction applies to each
optimal feasible assignment, including ties at the original scores.
-/
namespace TriangleFree.Dual
open Rates

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A B : Assignment n m}
    {F : Table n m ℚ} {R : Family n m}

theorem Exact.rates (h : Exact W S F R A) :
    ∃ T ⊆ R, ∃ C : Certificate W S F T, ValidRows W T ∧ Tight C A := by
  let T := tightRows R A
  have sub : T ⊆ R := Finset.filter_subset _ _
  have valid : ValidRows W T :=
    ⟨fun _ hr _ hx _ hs _ hy => h.1.1 _ (sub hr) _ hx _ (sub hs) _ hy,
      fun _ hr => h.1.2 _ (sub hr)⟩
  obtain ⟨w,nn,ineq⟩ := Rates.solve h (T := T) rfl
  let π := fun p => w (.inl p) - w (.inl (W.rev p))
  let fee := fun r => w (.inr r)
  have anti (p) : π (W.rev p) = -π p := by simp [π,W.inv p]
  let cap := fun v => priced F T π fee v (A v)
  have best (v) (U) (hU : U ∈ S v) : priced F T π fee v U ≤ cap v := by
    have nonpos : gain S A (atom v U) (priced F T π fee) ≤ 0 := by
      rw [gain_priced W S A F T (atom v U) w]
      exact (add_le_add_right (ineq v U hU) _).trans_eq (add_neg_cancel _)
    rw [atom_gain S A _ hU] at nonpos
    exact sub_nonpos.mp nonpos
  let C : Certificate W S F T := ⟨π,fee,cap,anti,nn,best⟩
  exact ⟨T,sub,C,valid,h.2.1,fun _ hr => (Finset.mem_filter.mp hr).2,fun _ => rfl⟩

theorem Exact.rates_at (h : Exact W S F R B) (feas : Feasible W S A)
    (opt : ∀ U, Feasible W S U → eval U F ≤ eval A F) :
    ∃ T ⊆ R, ∃ C : Certificate W S F T, ValidRows W T ∧ Tight C A := by
  have same : Exact W S F R A :=
    ⟨h.1,feas,fun μ law => (h.2.2 μ law).trans (opt B h.2.1)⟩
  exact same.rates

end TriangleFree.Dual
