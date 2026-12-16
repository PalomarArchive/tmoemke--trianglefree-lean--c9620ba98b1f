-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadOutcome
public import TriangleFree.NetDegreeCount

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}

noncomputable def sector (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun i => Link R A (G.edge i).1 (G.edge i).2

def multAt (M N : Word m) (F : Finset (Fin m)) (i : Fin m) (v : Fin n) : ℕ :=
  if i ∈ F ∧ ((G.edge i).1 = v ∨ (G.edge i).2 = v) then (M i).toNat + (N i).toNat else 0

noncomputable def excerpt (M : Word m) (A : Finset (Fin n)) (x : Transcript n m) :=
  x.filter fun p => p.1 ∈ component (G.unionAdj M (reported x)) A

noncomputable def view (M : Word m) (A : Finset (Fin n)) (x : Transcript n m) :=
  (G.sector (G.unionAdj M (reported x)) A, G.excerpt M A x)

end TriangleFree.Graph
