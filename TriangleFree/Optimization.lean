-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Deletion
public import TriangleFree.Existence
public import TriangleFree.Factor
public import TriangleFree.Uniform
public import TriangleFree.Lift
public import TriangleFree.Separation

@[expose] public section

/-! Composition. No external LP theorem is assumed implicitly. The hypotheses
geom and lp expose exactly where a graph construction and an optimizer enter. -/
namespace TriangleFree
variable {n m d r : ℕ}

theorem exact_at {G : Graph n m} {M : Word m} {L : Lift m d r}
    (hM : M ∈ G.family) (cert : G.Conditions M L) :
    Exact G.family M (G.cone M L) := by
  intro y
  refine ⟨?_, G.cone_forward cert.extend y⟩
  intro hy
  apply cone_of_supports hM
  apply G.supports_of_covered hy.1
  intro w hw hc
  exact cert.compare w hw hc (G.nonnegative_of_covered hw hc) y hy

theorem valid_of_conditions (G : Graph n m) (w : Vec m)
    (L : Word m → Lift m d r) (solve : Solver m)
    (geom : ∀ M ∈ G.family, G.Conditions M (L M))
    (lp : ∀ M ∈ G.family, Correct M (G.cone M (L M)) w (solve M)) :
    Valid G.family w solve :=
  fun M hm => ⟨_, exact_at hm (geom M hm), lp M hm⟩

theorem best_matching (G : Graph n m) (w : Vec m)
    (L : Word m → Lift m d r) (solve : Solver m)
    (geom : ∀ M ∈ G.family, G.Conditions M (L M))
    (lp : ∀ M ∈ G.family, Correct M (G.cone M (L M)) w (solve M)) :
    Best G.family w (optimize solve Graph.emptyWord (rounds m)) := by
  rw [optimize_eq]
  exact run_uniform (valid_of_conditions G w L solve geom lp) ((G.mem_family _).mpr G.empty_feasible)

theorem best_factor (G : Graph n m) (w : Vec m)
    (L : Word m → Lift m d r) (solve : Solver m)
    (geom : ∀ M ∈ G.family, G.Conditions M (L M))
    (lp : ∀ M ∈ G.family, Correct M (G.cone M (L M)) (G.factorWeights w) (solve M)) :
    let X := optimize solve Graph.emptyWord (rounds m)
    (G.Factor X ∧ ∀ N, G.Factor N → value w N ≤ value w X) ∨ ¬ ∃ N, G.Factor N :=
  G.best_factor_or_infeasible (best_matching G _ L solve geom lp)

/-- The reference execution enumerates a supplied finite family. -/
theorem reference_best (S : Finset (Word m)) (w : Vec m) (M : Word m) (hM : M ∈ S) :
    Best S w (optimize (referenceReply S w) M (rounds m)) := by
  rw [optimize_eq]
  exact run_uniform (referenceReply_valid S w) hM

end TriangleFree
