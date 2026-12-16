-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleParity
public import TriangleFree.VisibleSpine

@[expose] public section

/-! Uniform structural bounds for the actual graph at a projected rigid
pair. The component consists of all triangles linked by edge sharing.
The deficit uses the two color classes with multiplicity. -/
namespace TriangleFree.Graph
open Visible

variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}

theorem small_union (a : G.Feasible M) (b : G.Feasible N) : Small (G.unionAdj M N) :=
  fun x S h => (union_card (G.paint_good a) (G.paint_good b) x S h).2

theorem visible_component (a : G.Feasible M) (b : G.Feasible N) (rigid : G.Rigid M N)
    (t : Tri (G.unionAdj M N) A) :
    let S := component (G.unionAdj M N) A
    let R := Link (G.unionAdj M N) A
    let P := G.paint M
    let Q := G.paint N
    S.card ≤ 57 ∧
    (∑ x ∈ S, (4 - multi P Q R S x)) + 2 * edges (common P Q R) S ≤ 6 ∧
    (oddVerts P Q R S).card % 2 = 0 ∧
    (oddVerts P Q R S).card + 2 * edges (common P Q R) S ≤ 6 := by
  let S := component (G.unionAdj M N) A
  let R := Link (G.unionAdj M N) A
  have P := G.paint_good a
  have Q := G.paint_good b
  have inc : ∀ x y, R x y → Union (G.paint M) (G.paint N) x y := fun _ _ e => link_sub e
  have sym : ∀ x y, R x y → R y x := link_sym _ _
  have irr : ∀ x, ¬R x x := fun x e => e.1 rfl
  obtain ⟨dense,size⟩ := full_component (G.small_union a b) (G.no_chain a b rigid) t
  have d := deficit_bound P Q inc dense
  have e : mass (common (G.paint M) (G.paint N) R) S S =
      2 * edges (common (G.paint M) (G.paint N) R) S := by
    refine handshake ?_ (fun x k => irr x k.1) _
    rintro x y ⟨f,g,h⟩
    exact ⟨sym x y f,(P.sym _ _).trans g,(Q.sym _ _).trans h⟩
  refine ⟨size,?_,odd_bound P Q inc dense sym irr⟩
  rw [e] at d
  exact d

end TriangleFree.Graph
