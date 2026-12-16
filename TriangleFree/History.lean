-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Start

@[expose] public section

/-! Reading a dual certificate from a sequence of live contractions.
Only the surviving steps are recorded. The proof does not assume
that the tests have been checked for oddness or laminarity. -/
namespace TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m}

/-- Replay the remaining sites in a legal order. Initial tests are
singletons at their respective gates. -/
inductive History (W : Wires n m) : Family n m → Row n m → Prop
  | start {A : Row n m} (base : ∀ t ∈ A, ∃ i, t.2.1 = {i} ∧ t.2.2 = false) :
      History W ∅ A
  | step {H : Family n m} {A B : Row n m} {k : ℕ} (prev : History W H A)
      (C : Circuit W H k) (edit : Edit A B) (live : C.row ⊆ B) :
      History W (insert C.row H) B

theorem History.valid {H : Family n m} {A : Row n m} (h : History W H A) :
    ValidRows W H ∧ Frontier H A := by
  induction h with
  | start base =>
    refine ⟨by simp [ValidRows,Laminar], ⟨?_, by simp⟩⟩
    rintro ⟨v,T,b⟩ ha ⟨w,U,c⟩ hb ne gate
    obtain ⟨i,hi,off⟩ := base _ ha
    obtain ⟨j,hj,off'⟩ := base _ hb
    change v = w at gate
    change Disjoint T U
    change T = {i} at hi
    change U = {j} at hj
    change b = false at off
    change c = false at off'
    subst_vars
    have e : i ≠ j := by rintro rfl; contradiction
    simp [e]
  | step _ C edit live ih => exact C.install ih.1 ih.2 edit live

/-- An agreed collection of terminal lifts. The comparison at each
gate uses all frozen and active price terms. No global optimum is
required as input. -/
structure Terminal (W : Wires n m) (S : Domain n m) (G : Table n m ℝ) where
  rows : Family n m
  visible : Row n m
  history : History W rows visible
  adjustment : Port n m → ℝ
  skew : ∀ p, adjustment (W.rev p) = -adjustment p
  charge : Row n m → ℝ
  positive : ∀ r ∈ rows, 0 ≤ charge r
  assignment : Assignment n m
  agrees : Agrees W assignment
  one : ∀ r ∈ rows, ∃ t ∈ r, readTest assignment t = 1 ∧
    ∀ u ∈ r, u ≠ t → readTest assignment u = 0
  localMax : ∀ v, MaxWord (S v) (priced G rows adjustment charge v) (assignment v)

namespace Terminal
variable {G : Table n m ℝ} (T : Terminal W S G)

noncomputable def certificate : Certificate W S G T.rows where
  price := T.adjustment
  fee := T.charge
  cap v := priced G T.rows T.adjustment T.charge v (T.assignment v)
  anti := T.skew
  nonneg := T.positive
  localBound v := (T.localMax v).2

theorem tight : Tight T.certificate T.assignment := by
  refine ⟨⟨fun v => (T.localMax v).1, T.agrees⟩, ?_, fun _ => rfl⟩
  intro r hr
  obtain ⟨t,mem,one,rest⟩ := T.one r hr
  rw [eval_row, Finset.sum_eq_single t]
  · unfold readTest at one
    simp only [test, one, ZMod.val_one, Nat.cast_one]
  · intro u hu ne
    have zero := rest u hu ne
    unfold readTest at zero
    simp only [test, zero, ZMod.val_zero, Nat.cast_zero]
  · exact fun h => (h mem).elim

theorem optimal : Exact W S G T.rows T.assignment := tight_bound T.history.valid.1 T.tight

end Terminal
end TriangleFree.Dual

namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {F : Table n m ℚ}

/-- The remaining global construction is only needed if the initial
real maximizing words do not already agree on every wire. -/
def Resolve (W : Wires n m) (S : Domain n m) (F : Table n m ℚ) : Prop :=
  ∀ d, IndependentOn Finset.univ d → Dual.Generic S (perturb F d) →
    ∀ A, Start W S (perturb F d) A → ¬Agrees W A → Nonempty (Terminal W S (perturb F d))

theorem dual_of_resolve (exchange : ∀ v, Exchange (S v) (F v))
    {Z : Assignment n m} (feas : Feasible W S Z) (solve : Resolve W S F) : Approx W S F := by
  apply Approx.rational (K := ℝ)
  intro ε hp
  obtain ⟨d, hi, close, gen, start⟩ := initial_state exchange feas hp
  obtain ⟨A,hA⟩ := start 0 (by simp)
  refine ⟨perturb F d, close, ?_⟩
  by_cases ok : Agrees W A
  · exact ⟨∅, A, Start.agreement (π := 0) hA (by simp) ok⟩
  rw [add_zero] at hA
  obtain ⟨T⟩ := solve d hi gen A hA ok
  exact ⟨T.rows, T.assignment, T.optimal⟩

end TriangleFree.Search
