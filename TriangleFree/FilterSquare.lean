-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FilterSign
public import TriangleFree.InspectTriangles
public import TriangleFree.NetSquareBase

@[expose] public section

/-! For the single-edge test examine just the list of reported triangles,
shared by every invocation in one transcript. -/
namespace TriangleFree.Graph
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

def checkSingle (triangles : Finset (Finset (Fin n))) (a : Star m) (i : Fin m) : Bool :=
  decide (M i = false ∧ i ∈ a.1.val ∧
    ((G.edge i).1 ∈ queries s ∧ (G.edge i).2 ∈ queries s)) &&
  scanAll triangles fun A => decide (¬ ((G.edge i).1 ∈ A ∧ (G.edge i).2 ∈ A))

theorem checkSingle_iff (a : Star m) (i : Fin m) :
    G.checkSingle M s (G.checkTriangles M (scanN s)) a i = true ↔ G.newSingle M s a i := by
  simp only [checkSingle, Bool.and_eq_true, scanAll_iff, decide_eq_true_eq, mem_checkTriangles,
    scanN_eq, mem_queries, newSingle, innerEdge, not_exists, not_and, and_assoc]

def checkSquare : Bool :=
  let triangles := G.checkTriangles M (scanN s)
  scanAll s fun p => decide (∀ i j, i ≠ j →
    G.checkSingle M s triangles p.2 i = true → G.checkSingle M s triangles p.2 j = true →
    G.readSign (G.double M) p.1 p.2 false (Fin.castAdd 2 j) =
    -G.readSign (G.double M) p.1 p.2 false (Fin.castAdd 2 i))

theorem checkSquare_iff : G.checkSquare M s = true ↔ G.squareOK M s := by
  simp only [checkSquare, scanAll_iff, decide_eq_true_eq, checkSingle_iff]
  constructor
  · exact fun h x a ha => h (x,a) ha
  · rintro h ⟨x,a⟩ ha
    exact h x a ha

end TriangleFree.Graph
