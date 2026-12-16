-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleGraph

@[expose] public section

/-! No optimization over the doubled family is required. Its first projection
preserves the original signed objective, and split induction only needs the
directions of its indecomposable extensions at one fixed incumbent. -/
namespace TriangleFree.Graph

open DoubleWord
variable {n m d r : ℕ} (G : Graph n m)

/-- Put all costs on copy one. -/
def doubleWeights (n : ℕ) (w : Vec m) : Vec (m + (m + (n + n))) :=
  Fin.append w 0

@[simp] theorem value_doubleWeights (w : Vec m) (B : DoubleWord n m) :
    value (doubleWeights n w) B = value w (first B) := by
  unfold value
  rw [Fin.sum_univ_add]
  simp [doubleWeights, first]

theorem dot_doubleWeights (w : Vec m) (A B : DoubleWord n m) :
    dot (doubleWeights n w) (diff A B) = dot w (diff (first A) (first B)) := by
  simp only [dot_diff, value_doubleWeights]

theorem best_double_iff {A : DoubleWord n m} (ha : G.DoubleFeasible A) (w : Vec m) :
    Best G.doubleFamily (doubleWeights n w) A ↔ Best G.family w (first A) := by
  constructor
  · intro best
    refine ⟨(G.mem_family _).mpr ha.left, fun N hn => ?_⟩
    obtain ⟨B,hB,rfl⟩ := (G.double_projection _).mpr hn
    simpa only [value_doubleWeights] using best.2 B hB
  · intro best
    refine ⟨(G.mem_doubleFamily _).mpr ha, fun B hb => ?_⟩
    simp only [value_doubleWeights]
    exact best.2 _ ((G.double_projection _).mp ⟨B,hb,rfl⟩)

theorem best_double {w : Vec m} {M : Word m} (best : Best G.family w M) :
    Best G.doubleFamily (doubleWeights n w) (G.double M) := by
  apply (G.best_double_iff (G.double_feasible ((G.mem_family _).mp best.1)) w).mpr
  rwa [first_double]

theorem extends_of_double {M : Word m} {L : Lift m d r} (hm : G.Feasible M)
    (base : ∀ B ∈ G.doubleFamily, first B ≠ M →
      Indecomposable G.doubleFamily (G.double M) B → L.Projects (diff M (first B))) :
    L.Extends G.family M := by
  refine ⟨_, G.doubleFamily, G.double M, Fin.castAdd (m + (n + n)),
    (G.mem_doubleFamily _).mpr (G.double_feasible hm), G.first_double M,
    fun N hn => (G.double_projection N).mpr hn, ?_⟩
  intro B hB _ hi
  change L.Projects (diff M (first B))
  by_cases eq : first B = M
  · rw [eq, show diff M M = 0 by funext i; simp [diff]]
    exact L.closed.zero
  · exact base B hB eq hi

end TriangleFree.Graph
