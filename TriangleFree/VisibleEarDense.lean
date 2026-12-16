-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleEarCost

@[expose] public section

/-! Four odd sites force no common edge, minimum simple degree three,
and exactly two fewer edges than twice the number of vertices. -/
namespace TriangleFree.Graph
open Visible
open scoped Classical

variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}

theorem visible_dense (a : G.Feasible M) (b : G.Feasible N) (rigid : G.Rigid M N)
    (t : Tri (G.unionAdj M N) A)
    (four : 4 ≤ (oddVerts (G.paint M) (G.paint N) (Link (G.unionAdj M N) A)
      (component (G.unionAdj M N) A)).card) :
    let S := component (G.unionAdj M N) A
    let R := Link (G.unionAdj M N) A
    edges (common (G.paint M) (G.paint N) R) S = 0 ∧
      mass R S S + 4 = 4 * S.card ∧ ∀ x ∈ S, 3 ≤ (S.filter (R x)).card := by
  let S := component (G.unionAdj M N) A
  let R := Link (G.unionAdj M N) A
  let P := G.paint M
  let Q := G.paint N
  let f := cost P Q R S
  have P₁ := G.paint_good a
  have Q₁ := G.paint_good b
  have inc : ∀ x y, R x y → Union P Q x y := fun _ _ e => link_sub e
  have eq : (∑ x ∈ S, f x) + mass R S S + (oddVerts P Q R S).card = 4 * S.card :=
    cost_sum P₁ Q₁ inc S
  have even := handshake (R := R) (link_sym _ _) (fun x h => h.1 rfl) S
  have lower : 4 * S.card ≤ mass R S S + 6 :=
    (full_component (G.small_union a b) (G.no_chain a b rigid) t).1
  have ne : mass R S S + 6 ≠ 4 * S.card := no_sparse P₁ Q₁ inc t four
  change 4 ≤ (oddVerts P Q R S).card at four
  have tight : mass R S S + 4 = 4 * S.card := by omega
  have z : ∑ x ∈ S, f x = 0 := by omega
  have zero (x : Fin n) (hx : x ∈ S) : f x = 0 := by
    have le : f x ≤ ∑ y ∈ S, f y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    omega
  refine ⟨?_,tight,?_⟩
  · have c : mass (common P Q R) S S = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro x hx
      exact Nat.eq_zero_of_le_zero ((cost_at P₁ Q₁ inc S x).2.1.trans_eq (zero x hx))
    have sym (x y) (h : common P Q R x y) : common P Q R y x :=
      ⟨link_sym _ _ _ _ h.1,(P₁.sym _ _).trans h.2.1,(Q₁.sym _ _).trans h.2.2⟩
    rw [handshake sym (fun x h => h.1.1 rfl) S] at c
    change edges (common P Q R) S = 0
    omega
  · intro x hx
    by_contra g
    have k : (S.filter (R x)).card ≤ 2 := Nat.le_of_not_gt g
    exact (Nat.ne_of_gt (show 0 < f x from cost_pos x k)) (zero x hx)

end TriangleFree.Graph
