-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TwoPrices

@[expose] public section

/-!
A necessary condition for failure of the laminar dual. The quantifiers
allow the law that beats an assignment to depend on the family of rows.
They impose no common witness for incompatible families.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {W : Wires n m} {F : Table n m ℚ}

def GapAt (W : Wires n m) (S : Domain n m) (G : Table n m ℝ) :=
  ∀ R, ValidRows W R → ∀ A, Feasible W S A →
    ∃ μ, Admissible W S R μ ∧ eval A G < expect S μ G

/-- If the rational dual fails, the gap persists at all sufficiently
small perturbations. At every independent one the search reaches a
continuation, where the second cycle, if present, supplies two rows
on which the gap still has to hold simultaneously. -/
theorem necessary (exchange : ∀ v, Exchange (S v) (F v))
    {Z : Assignment n m} (feas : Feasible W S Z)
    (fails : ¬∃ R A, Dual.Exact W S F R A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, IndependentOn Finset.univ d →
      Close S (liftTable ℝ F) (perturb F d) ε →
      GapAt W S (perturb F d) ∧ Nonempty (Continuation W S F d) := by
  have no : ¬Approx W S (liftTable ℝ F) :=
    fun h => fails (exact_of_perturbations h.rational)
  unfold Approx at no
  obtain ⟨ε,hε⟩ := not_forall.mp no
  have pos := (not_imp.mp hε).1
  refine ⟨ε,pos,fun d ind close => ?_⟩
  have absent : ¬∃ R A, Dual.Exact W S (perturb F d) R A :=
    fun h => hε fun _ => ⟨_,close,h⟩
  constructor
  · intro R valid A feasible
    by_contra! h
    exact absent ⟨R,A,valid,feasible,h⟩
  rcases first_stage exchange feas ind with term | Q
  · obtain ⟨T⟩ := term
    exact (absent ⟨T.rows,T.assignment,T.optimal⟩).elim
  exact Q

end TriangleFree.Search
