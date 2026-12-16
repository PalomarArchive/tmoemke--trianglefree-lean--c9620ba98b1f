-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-! A mixed triangle offers at least two centers. In a support of
maximum degree three, a vertex is offered by at most two triangles:
one incident edge of each color determines the entire triangle. -/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}

noncomputable def corners (P : Paint α) (A : Finset α) :=
  A.filter fun x => ∃ y z, A = {x,y,z} ∧ P x y ≠ P x z

theorem corner {x y z : α} {A : Finset α} (e : A = {x,y,z}) (op : P x y ≠ P x z) :
    x ∈ corners P A :=
  mem_filter.mpr ⟨by simp [e],y,z,e,op⟩

theorem Proper.two_corners (h : Proper P F) (A : Finset α) (mem : A ∈ F) :
    2 ≤ (corners P A).card := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp (h.size A mem)
  have byY : ({x,y,z} : Finset α) = {y,x,z} := insert_comm x y _
  have byZ : ({x,y,z} : Finset α) = {z,x,y} := by rw [pair_comm y z, insert_comm x z]
  have cy (ne : P x y ≠ P y z) := corner (P := P) byY (by rwa [h.sym y x])
  have cz (ne : P x z ≠ P y z) := corner (P := P) byZ (by rwa [h.sym z x,h.sym z y])
  apply one_lt_card.mpr
  by_cases eq : P x y = P x z
  · have ne := h.mixed _ _ _ mem eq
    exact ⟨y,cy ne,z,cz (eq ▸ ne),yz⟩
  have cx := corner (P := P) (A := {x,y,z}) rfl eq
  by_cases e : P x y = P y z
  · exact ⟨x,cx,z,cz (fun g => eq (e.trans g.symm)),xz⟩
  · exact ⟨x,cx,y,cy e,xy⟩

theorem Proper.few_corners (h : Proper P F) (x : α)
    (bound : ((F.biUnion id).filter (Edge F x)).card ≤ 3) (D : Finset F) :
    (D.filter fun A => x ∈ corners P A.val).card ≤ 2 := by
  let N := (F.biUnion id).filter (Edge F x)
  let R := N.filter fun y => P x y = true
  let B := N.filter fun z => ¬P x z = true
  have nb : R.card + B.card ≤ 3 := (card_filter_add_card_filter_not
    (s := N) (fun y => P x y = true)).trans_le bound
  have cap : (R ×ˢ B).card ≤ 2 := by
    rw [card_product]
    rcases (show R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 3 by omega) with
      e | e | e | e <;> rw [e] <;> omega
  have neigh (y : α) (e : Edge F x y) : y ∈ N := by
    refine mem_filter.mpr ⟨?_,e⟩
    obtain ⟨_,A,ha,_,hy⟩ := e
    exact mem_biUnion.mpr ⟨A,ha,hy⟩
  rw [← card_image_of_injective _ Subtype.coe_injective]
  refine le_trans (card_le_card (t := (R ×ˢ B).image fun t => ({x,t.1,t.2} : Finset α)) ?_)
    (card_image_le.trans cap)
  intro A ha
  obtain ⟨T,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨_,y,z,e,op⟩ := mem_filter.mp (mem_filter.mp ht).2
  have mem : {x,y,z} ∈ F := e ▸ T.property
  obtain ⟨u,v,_⟩ := h.edges mem
  apply mem_image.mpr
  by_cases eq : P x y = true
  · exact ⟨(y,z),mem_product.mpr ⟨mem_filter.mpr ⟨neigh y u,eq⟩,
      mem_filter.mpr ⟨neigh z v,fun g => op (eq.trans g.symm)⟩⟩,e.symm⟩
  · have f : P x z = true := by cases b : P x z <;> simp_all
    exact ⟨(z,y),mem_product.mpr ⟨mem_filter.mpr ⟨neigh z v,f⟩,
      mem_filter.mpr ⟨neigh y u,eq⟩⟩,by simp only [e,pair_comm z y]⟩

theorem Proper.center_injection (h : Proper P F)
    (sparse : ∀ x ∈ F.biUnion id, ((F.biUnion id).filter (Edge F x)).card ≤ 3) :
    ∃ c : F → α, Function.Injective c ∧ ∀ A, c A ∈ corners P A.val := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun A : F => corners P A.val)).mp
  intro D
  let T := D.biUnion fun A => corners P A.val
  have eq : ∑ A ∈ D, (corners P A.val).card =
      ∑ x ∈ T, (D.filter fun A => x ∈ corners P A.val).card := by
    have same (A : F) (ha : A ∈ D) :
        (corners P A.val).card = ∑ x ∈ T, if x ∈ corners P A.val then 1 else 0 := by
      have sub : corners P A.val ⊆ T := fun _ hx => mem_biUnion.mpr ⟨A,ha,hx⟩
      simp [inter_eq_right.mpr sub]
    rw [sum_congr rfl same, sum_comm]
    exact sum_congr rfl fun x _ => by simp
  have le : 2 * D.card ≤ 2 * T.card := by
    calc
      _ = ∑ _A ∈ D, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ A ∈ D, (corners P A.val).card :=
        sum_le_sum fun A _ => h.two_corners A.val A.property
      _ = _ := eq
      _ ≤ ∑ _x ∈ T, 2 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨A,_,ha⟩ := mem_biUnion.mp hx
        have m : x ∈ F.biUnion id := mem_biUnion.mpr ⟨A.val,A.property,(mem_filter.mp ha).1⟩
        exact h.few_corners x (sparse x m) D
      _ = _ := by simp [Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left le (by decide)

end TriangleFree.Turn
