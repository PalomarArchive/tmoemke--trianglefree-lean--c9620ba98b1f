-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleComponent

@[expose] public section

/-! Six odd vertices would consume every available deficit. On the last
nonempty layer every vertex would then need at least three incidences.
The two incidences reaching the preceding layers are counted again there,
contradicting density of the preceding layers. -/
namespace TriangleFree.Graph
open Visible
open scoped Classical

variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}

theorem visible_four (a : G.Feasible M) (b : G.Feasible N) (rigid : G.Rigid M N)
    (t : Tri (G.unionAdj M N) A) :
    (oddVerts (G.paint M) (G.paint N) (Link (G.unionAdj M N) A)
      (component (G.unionAdj M N) A)).card ≤ 4 := by
  let U := G.unionAdj M N
  let S := component U A
  let R := Link U A
  let P := G.paint M
  let Q := G.paint N
  let d := multi P Q R S
  let O := oddVerts P Q R S
  have P₁ := G.paint_good a
  have Q₁ := G.paint_good b
  have inc : ∀ x y, R x y → Union P Q x y := fun _ _ e => link_sub e
  have sym : ∀ x y, R x y → R y x := link_sym _ _
  have small := G.small_union a b
  obtain ⟨dense,_⟩ := full_component small (G.no_chain a b rigid) t
  have paid : (∑ x ∈ S, (4 - d x)) + mass (common P Q R) S S ≤ 6 :=
    deficit_bound P₁ Q₁ inc dense
  have parity : O.card % 2 = 0 := (G.visible_component a b rigid t).2.2.1
  have sub : O ⊆ S := Finset.filter_subset _ _
  have l := Finset.card_le_card sub
  change O.card ≤ 4
  by_contra neg
  have six : 6 ≤ O.card := by omega
  have fee (x : Fin n) : (if x ∈ O then 1 else 0) ≤ 4 - d x := by
    split
    · rename_i h
      have e : d x % 2 = 1 := (Finset.mem_filter.mp h).2
      have f : d x ≤ 4 := multi_bound P₁ Q₁ R S x
      omega
    · omega
  have F : (∑ x ∈ S, if x ∈ O then 1 else 0) = O.card := by
    simp [Finset.inter_eq_right.mpr sub]
  have low : 6 ≤ ∑ x ∈ S, (4 - d x) := by
    rw [← F] at six
    exact six.trans (Finset.sum_le_sum fun x _ => fee x)
  have cm : mass (common P Q R) S S = 0 := by omega
  have eq := total_multi inc S
  rw [cm,add_zero] at eq
  have cap : mass R S S + 6 ≤ 4 * S.card := by
    have e : (∑ x ∈ S, d x) + (∑ x ∈ S, (4 - d x)) = 4 * S.card := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _x ∈ S, 4 :=
          Finset.sum_congr rfl fun x _ => Nat.add_sub_of_le (multi_bound P₁ Q₁ R S x)
        _ = _ := by simp [Nat.mul_comm]
    change (∑ x ∈ S, d x) = mass R S S at eq
    omega
  have high (x : Fin n) (hx : x ∈ S) : 3 ≤ d x := by
    by_contra ne
    have lt : (∑ y ∈ S, if y ∈ O then 1 else 0) < ∑ y ∈ S, (4 - d y) := by
      apply Finset.sum_lt_sum (fun y _ => fee y)
      exact ⟨x,hx,by split <;> omega⟩
    omega
  have ex : ∃ k, layer U A k = S := by
    refine ⟨18,?_⟩
    ext x
    rw [mem_layer]
    constructor
    · rintro ⟨k,_,B,T,r,h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,B,⟨k,T,r⟩,h⟩
    · intro hx
      obtain ⟨B,h,hx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨k,hk,T,r⟩ := h.short (G.no_chain a b rigid)
      exact ⟨k,hk,B,T,r,hx⟩
  let k := Nat.find ex
  have e : layer U A k = S := Nat.find_spec ex
  have minimal : ∀ j < k, layer U A j ≠ S := fun j h => Nat.find_min ex h
  clear_value k
  cases k with
  | zero =>
    rw [layer_start t] at e
    have : S.card = 3 := e ▸ t.1
    omega
  | succ k =>
    let B := layer U A k
    let D := S \ B
    have bs : B ⊆ S := e ▸ layer_grows U A k
    have di : Disjoint B D := Finset.disjoint_left.mpr fun _ l r => (Finset.mem_sdiff.mp r).2 l
    have de : B ∪ D = S := Finset.union_sdiff_of_subset bs
    have dc := Finset.card_union_of_disjoint di
    rw [de] at dc
    have strict := Finset.card_lt_card (show B ⊂ S from
      ⟨bs,fun h => minimal k (by omega) (Finset.Subset.antisymm bs h)⟩)
    have old : 4 * B.card ≤ mass R B B + 6 := (layers small t k).1
    have reach : Joined R B D := by
      have r := new_links U A k
      rw [e] at r
      exact r
    have crossed := reach.mass_le
    have oldCost : mass R B S = mass R B B + mass R D B := by
      rw [mass_swap sym B S,← de,mass_union R di]
    have newCost : 3 * D.card ≤ mass R D S := by
      have zero : mass (common P Q R) D S = 0 := by
        have g := mass_union (common P Q R) di S
        rw [de,cm] at g
        omega
      rw [← Nat.add_zero (mass R D S),← zero,mass,mass,← Finset.sum_add_distrib]
      calc
        _ = ∑ _x ∈ D, 3 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
          rw [← count_identity inc]
          exact high x (Finset.mem_sdiff.mp hx).1
    have splitM := mass_union R di S
    rw [de] at splitM
    omega

end TriangleFree.Graph
