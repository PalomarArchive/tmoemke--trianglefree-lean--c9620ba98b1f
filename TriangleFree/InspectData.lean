-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectBounds

@[expose] public section

/-! All link queries for a component can share the same search.
The triangle table passed to `seedData` may itself be shared by all
component searches on the same pair of words. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} (G : Graph n m) (M N : Word m) (A : Finset (Fin n))

def seedData (ts : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Fin n) × (Fin n → Fin n → Bool) :=
  let reached := reachRounds ts A 38
  (reached.biUnion id,fun x y => decide (x ≠ y ∧ ∃ B ∈ reached, x ∈ B ∧ y ∈ B))

theorem seedData_eq : seedData (G.checkTriangles M N) A = (G.checkComp M N A,G.checkLink M N A) :=
  rfl

def checkData := seedData (G.checkTriangles M N) A

theorem checkData_eq : G.checkData M N A = (G.checkComp M N A,G.checkLink M N A) :=
  rfl

end TriangleFree.Graph
