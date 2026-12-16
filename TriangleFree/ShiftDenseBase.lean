-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftApply
public import TriangleFree.NetDegreeCount
public import TriangleFree.VisibleParity

@[expose] public section

/-! Edges of a triangle component and the two-colour degree cap.
No feasibility of monochromatic triangles is assumed. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

noncomputable def area (X Y : Word m) (A : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun i => Link (G.unionAdj X Y) A (G.edge i).1 (G.edge i).2

theorem slim_paint {X : Word m} (a : ∀ v, G.degree X v ≤ 2) (x i j k : Fin n) :
    i ≠ j → i ≠ k → j ≠ k →
    G.paint X x i = true → G.paint X x j = true → G.paint X x k = true → False := by
  intro ij ik jk hi hj hk
  have bound := a x
  rw [G.degree_paint] at bound
  have le := (subset_sum (G.paint X) x {i,j,k}).trans bound
  rw [sum_insert (by simp [ij,ik]),sum_insert (by simpa using jk),sum_singleton,hi,hj,hk] at le
  norm_num [bit] at le

end TriangleFree.Graph
