-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetOutcome
public import TriangleFree.CompareRecords

@[expose] public section

namespace TriangleFree.Graph
open Visible Query Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

noncomputable def nearby (M N : Word m) (v : Fin n) : Finset (Fin n) :=
  univ.filter (G.unionAdj M N v)

noncomputable def through (M N : Word m) (v : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter (fun A => Tri (G.unionAdj M N) A ∧ v ∈ A)

noncomputable def around (M N : Word m) (v : Fin n) : Finset (Fin n) :=
  insert v (G.nearby M N v ∪ (G.through M N v).biUnion (component (G.unionAdj M N)))

theorem mem_nearby {M N : Word m} {u v : Fin n} :
    u ∈ G.nearby M N v ↔ G.unionAdj M N v u := by simp [nearby]

theorem mem_through {M N : Word m} {v : Fin n} {A : Finset (Fin n)} :
    A ∈ G.through M N v ↔ Tri (G.unionAdj M N) A ∧ v ∈ A := by simp [through]

end TriangleFree.Graph
