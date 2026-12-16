-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarGeometry
public import TriangleFree.EarWheel
public import TriangleFree.EarRim
public import TriangleFree.EarTransferPerm
public import TriangleFree.VisibleEarDense

@[expose] public section

/-! Four odd vertices force a wheel. Reflecting the rim changes the
coloring and preserves both degrees at every vertex, contradicting
rigidity even in the presence of edges outside this component. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}

theorem visible_two (a : G.Feasible M) (b : G.Feasible N) (r : G.Rigid M N)
    (t : Tri (G.unionAdj M N) A) :
    (oddVerts (G.paint M) (G.paint N) (Link (G.unionAdj M N) A)
      (component (G.unionAdj M N) A)).card ≤ 2 := by
  by_contra! h
  have parity := (G.visible_component a b r t).2.2.1
  let R := G.unionAdj M N
  let E := Link R A
  let S := component R A
  have four : 4 ≤ (oddVerts (G.paint M) (G.paint N) (Link (G.unionAdj M N) A)
      (component (G.unionAdj M N) A)).card := by omega
  obtain ⟨zero,dense,high⟩ := G.visible_dense a b r t four
  obtain ⟨x,_,set,lo,hi,rich,bound⟩ := G.component_center a b r t dense high
  let D := S.filter (E x)
  have sym : ∀ i j, E i j → E j i := link_sym _ _
  have irr : ∀ i, ¬ E i i := fun i e => e.1 rfl
  change 3 ≤ D.card at lo
  obtain ⟨p,inj,range,adj⟩ := rim_order (E := E) (D := D) sym irr rfl lo hi rich bound
  have image : univ.image p = D := by
    ext y
    rw [mem_image, range]
    simp
  have shape : S = insert x (univ.image p) := by rw [image]; exact set
  have hub (i) : E x (p i) := (mem_filter.mp ((range _).mpr ⟨i,rfl⟩)).2
  have off (i) : p i ≠ x := (hub i).1.symm
  have anti := G.component_exclusive zero
  obtain ⟨deg,π,pres,degs,diff⟩ := wheel_swap (G.paint_good a) (G.paint_good b)
    sym irr anti lo hi shape hub inj off adj
  obtain ⟨f,fs,fe,du,dm⟩ := extend_rim_symmetry sym (fun _ _ h => h.vertices.1)
    shape hub inj off π pres degs diff
  have ex (i j) (e : E i j) : G.paint M i j ≠ G.paint N i j := by
    rw [anti i j e]
    cases G.paint M i j <;> decide
  let i : Fin D.card := ⟨0,by omega⟩
  exact G.ear_perm a b A f fs fe ex du dm ⟨p i,(hub i).vertices.2,deg i⟩ r

end TriangleFree.Graph
