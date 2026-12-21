-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceGraph
public import StrongFace.FaceMain

/-!
# Exact real objectives on arbitrary finite simple graphs

The integer controller is uniform in the graph and in the weights.
An initial request checks factor feasibility. If feasible, the controller
constructs short integer prices exposing precisely the real optimum set.
One final request returns the incidence word, with the original factor flag.
-/
@[expose] public section
namespace StrongFace

open TriangleFreePublication

variable {n m : ℕ}

/-- An executable interface for any supplied sign function. The sign
of zero is nonnegative. The true answer is needed only on the tests made. -/
def optimizeWith (edge : Fin m → Fin n × Fin n) (mode : Bool)
    (g : Z m → Bool) : List Bool :=
  if mode = true ∧ Graph.call edge mode 0 = [false] then [false]
  else Graph.call edge mode (exposeWith (Graph.oracle edge mode) g)

/-- The only information about the real weights consists of answers to
exact binary tests of integer linear forms. -/
noncomputable def optimize (edge : Fin m → Fin n × Fin n) (mode : Bool)
    (w : R m) : List Bool :=
  optimizeWith edge mode (signOracle w)

/-- Both tasks on all finite simple graphs, including infeasible factors. -/
theorem real_optimization (edge : Fin m → Fin n × Fin n)
    (ordered : ∀ i, (edge i).1 < (edge i).2) (simple : Function.Injective edge)
    (w : R m) :
    (∃ X, optimize edge false w = List.ofFn X ∧ feasible edge X ∧
      ∀ Y, feasible edge Y → realValue w Y ≤ realValue w X) ∧
    ((∃ X, optimize edge true w = true :: List.ofFn X ∧ factorFeasible edge X ∧
      ∀ Y, factorFeasible edge Y → realValue w Y ≤ realValue w X) ∨
     (optimize edge true w = [false] ∧ ¬ ∃ X, factorFeasible edge X)) :=
  Graph.answer_both edge ordered simple expose expose_spec w

/-- This is an equality of optimal families. The representative may
depend on the graph and task, but all optimal ties survive. -/
theorem graph_exposure (edge : Fin m → Fin n × Fin n)
    (ordered : ∀ i, (edge i).1 < (edge i).2) (simple : Function.Injective edge)
    (mode : Bool) (w : R m)
    (hn : ∃ X, Graph.legal edge mode X) :
    let O := Graph.oracle edge mode
    let F := Graph.family edge mode
    (controller m).Safe O (signOracle w) (2^exponent m) (optCalls m) (signCalls m) ∧
    Bdd (expose O w) (2^exponent m) ∧ face F (expose O w) = opt F w :=
  binary_reduction _ _ w (Graph.binary edge mode)
    (Graph.oracle_correct edge ordered simple mode hn)

/-- All optimization requests, including the feasibility check and final
call, fit the same polynomial budget in the graph dimensions. -/
theorem graph_machine :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      ∀ {n m : ℕ} (e : Fin m → Fin n × Fin n),
        (∀ i, (e i).1 < (e i).2) → Function.Injective e →
        ∀ (mode : Bool) (p : Z m), Bdd p (2^exponent m) →
          let L := n + m + m * (exponent m + 3) + 1
          (Graph.request e mode p).length ≤ 3 * L^2 ∧
          tm.ComputesTidilyInTimeAndSpace (Graph.request e mode p) (Graph.call e mode p)
            (C * L^D) (C * L^D) := by
  obtain ⟨k,c,d,Q,hq,tm,_,h⟩ := Graph.call_time
  exact ⟨k,c,d,Q,hq,tm,fun e ho hs mode p => h e ho hs mode _ p⟩

end StrongFace
