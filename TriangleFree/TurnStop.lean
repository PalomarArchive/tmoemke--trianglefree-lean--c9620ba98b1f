-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnReduced

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring BookPath
open scoped Classical
variable {n : ℕ}

/-- An already separated initial stage has no book wires, transfers,
or deleted coordinates. Its terminal copy preserves every gate. -/
theorem stop_reduced (A : Stage n) (sep : A.Separated) {M : Word A.edges}
    (Y : (terminal A).State) (R : A.graph.TurnRule M) :
    ∃ (F : Copy A A (.refl _) (terminal A) Y (Panel.Layout.last _ _ _ sep) Y)
      (b : Books (terminal A) A.edges), F.Reduced R b := by
  let F : Copy A A (.refl _) (terminal A) Y (Panel.Layout.last _ _ _ sep) Y :=
    ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let b : Books (terminal A) A.edges :=
    ⟨Sigma.fst,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
  have inside (i : (terminal A).I) : i ∈ Set.range F.gate := ⟨i,rfl⟩
  refine ⟨F,b,fun q h => (h (inside q.1)).elim,fun q h => (h (inside q.1)).elim,
    fun _ _ i _ h => (h (inside i)).elim,?_,fun i h => (h (inside i)).elim⟩
  constructor
  · intro _ _ _ _ _ q _ h
    exact (h (inside q.1)).elim
  · intro _ _ _ _ _
    simp [b,Model.Replacement.refl]
  · intro _ _ _ _ _
    simp [b,Model.Replacement.refl]

end TriangleFree.Forest.Stage.Assembly.Copy
