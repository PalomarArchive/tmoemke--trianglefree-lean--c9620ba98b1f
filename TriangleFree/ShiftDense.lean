-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftDenseBase

@[expose] public section

/-! A dense component can be exchanged as one packet. Its total
absolute degree change is at most the deficit of its simple links.
Counting orientations twice rounds this deficit down to two. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

theorem slim_count {X : Word m} (a : ∀ v, G.degree X v ≤ 2)
    (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) (x : Fin n) :
    (Visible.count (G.paint X) R S x : ℚ) ≤ 2 := by
  let U := S.filter fun y => R x y ∧ G.paint X x y = true
  have eq : ∑ y ∈ U, bit (G.paint X x y) = (U.card : ℚ) := by
    calc
      _ = ∑ _y ∈ U, (1 : ℚ) :=
        sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2.2]; rfl
      _ = _ := by simp
  have h := a x
  rw [G.degree_paint] at h
  exact eq.symm.trans_le ((subset_sum _ _ _).trans h)

theorem link_paint (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) (X : Word m) (x : Fin n) :
    (∑ e ∈ univ.filter (fun i => Link R A (G.edge i).1 (G.edge i).2),
      G.incidence x e * bit (X e)) = (Visible.count (G.paint X) (Link R A) (component R A) x : ℚ) := by
  rw [← G.net_degree_count,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases hx : X i <;> simp [hx,incidence,bit,apply_ite Nat.cast]

theorem area_mark (X Y : Word m) (A : Finset (Fin n)) (x : Fin n) :
    let R := G.unionAdj X Y
    let S := component R A
    (∑ e ∈ G.area X Y A, G.edgeShift X Y e) x =
      (Visible.count (G.paint X) (Link R A) S x : ℚ) - Visible.count (G.paint Y) (Link R A) S x := by
  simp only [area,edgeShift,Finset.sum_apply,mul_sub,sum_sub_distrib,G.link_paint]

theorem area_out (X Y : Word m) (A : Finset (Fin n)) {x : Fin n}
    (outside : x ∉ component (G.unionAdj X Y) A) :
    (∑ e ∈ G.area X Y A, G.edgeShift X Y e) x = 0 := by
  have no (y : Fin n) : ¬ Link (G.unionAdj X Y) A x y := by
    rintro ⟨_,B,h,hx,_⟩
    exact outside (mem_filter.mpr ⟨mem_univ _,B,h,hx⟩)
  rw [G.area_mark]
  simp [Visible.count,no]

theorem area_local {X Y : Word m} (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (A : Finset (Fin n)) (x : Fin n) :
    let R := G.unionAdj X Y
    let S := component R A
    |(∑ e ∈ G.area X Y A, G.edgeShift X Y e) x| + ((S.filter (Link R A x)).card : ℚ) ≤ 4 := by
  let R := G.unionAdj X Y
  let S := component R A
  have inc : ∀ u v, Link R A u v → Visible.Union (G.paint X) (G.paint Y) u v :=
    fun _ _ h => link_sub h
  have le : (S.filter (Link R A x)).card ≤
      Visible.count (G.paint X) (Link R A) S x + Visible.count (G.paint Y) (Link R A) S x :=
    (Nat.le_add_right _ _).trans_eq (count_identity inc S x).symm
  have bound : ((S.filter (Link R A x)).card : ℚ) ≤
      (Visible.count (G.paint X) (Link R A) S x : ℚ) + Visible.count (G.paint Y) (Link R A) S x :=
    by exact_mod_cast le
  dsimp only
  rw [G.area_mark, ← le_sub_iff_add_le, abs_le]
  constructor <;> linarith [G.slim_count a (Link R A) S x,G.slim_count b (Link R A) S x]

theorem dense_step {X Y : Word m} (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (A : Finset (Fin n)) (dense : let R := G.unionAdj X Y; let S := component R A; ¬ mass (Link R A) S S + 4 ≤ 4*S.card) :
    Forest.Step (∑ e ∈ G.area X Y A, G.edgeShift X Y e) := by
  let R := G.unionAdj X Y
  let S := component R A
  let z := ∑ e ∈ G.area X Y A, G.edgeShift X Y e
  constructor
  · intro x
    refine ⟨(Visible.count (G.paint X) (Link R A) S x : ℤ) -
      Visible.count (G.paint Y) (Link R A) S x,?_⟩
    rw [G.area_mark]
    simp [S,R]
  · have eq : (∑ x, |z x|) = ∑ x ∈ S, |z x| := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro x _ no
      exact abs_eq_zero.mpr (G.area_out X Y A no)
    have le : (∑ x ∈ S, |z x|) + (mass (Link R A) S S : ℚ) ≤ 4 * (S.card : ℚ) := by
      simp only [mass,Nat.cast_sum,← sum_add_distrib]
      refine le_trans (b := ∑ _x ∈ S, (4 : ℚ)) ?_ (by simp [mul_comm])
      exact sum_le_sum fun x _ => G.area_local a b A x
    have even := handshake (link_sym R A) (fun _ h => h.1 rfl) S
    change ¬ mass (Link R A) S S + 4 ≤ 4 * S.card at dense
    have deficit : 4 * S.card ≤ mass (Link R A) S S + 2 := by omega
    have cast : 4 * (S.card : ℚ) ≤ (mass (Link R A) S S : ℚ) + 2 := by exact_mod_cast deficit
    change (∑ x, |z x|) ≤ 2
    rw [eq]
    linarith

end TriangleFree.Graph
