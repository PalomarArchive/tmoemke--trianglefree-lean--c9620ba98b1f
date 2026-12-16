-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnSector

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}

abbrev TurnKey (n m : ℕ) := Finset (Fin m) × Transcript n m

/-- Only the edges of a single triangle component and the answers at
its vertices can enter this rule. A partner can be prescribed at
either end, subject to disjointness at that vertex. -/
structure TurnRule (G : Graph n m) (M : Word m) where
  pair : TurnKey n m → Fin n → Fin m → Fin m → Prop
  pairs : ∀ K v, Prescription (pair K v)
  valid : ∀ K v i j, pair K v i j → i ∈ K.1 ∧ ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧
    M i ≠ reported K.2 i ∧ M j = reported K.2 i

def noTurns (G : Graph n m) (M : Word m) : G.TurnRule M where
  pair _ _ _ _ := False
  pairs _ _ := ⟨False.elim,False.elim,fun h => h.elim⟩
  valid _ _ _ _ := False.elim

end TriangleFree.Graph
