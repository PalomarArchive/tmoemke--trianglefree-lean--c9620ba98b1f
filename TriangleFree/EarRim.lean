-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarRimBase
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
A cyclic ordering of the link. At order four take a pair of opposite
points and enumerate their two common neighbors in the remaining places.
All four spokes to the center are independent of this enumeration.
-/
namespace TriangleFree.Graph.Visible
open scoped Classical
open Finset
variable {α : Type*} [DecidableEq α] {E : α → α → Prop} {D : Finset α}

theorem rim_four (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x) (hd : D.card = 4)
    (reg : ∀ y ∈ D, (D.filter (E y)).card = 2) :
    ∃ p : Fin 4 → α, Function.Injective p ∧ (∀ y, y ∈ D ↔ ∃ i, p i = y) ∧
      ∀ i j, E (p i) (p j) ↔ (i.val+1)%4 = j.val ∨ (j.val+1)%4 = i.val := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨y,hy,yx,no⟩ := rim_missing hd reg hx
  have rev : ¬ E y x := fun h => no (sym _ _ h)
  have size : ((D.erase x).erase y).card = 2 := by
    rw [← rim_four_link irr hd reg hx hy yx no,reg x hx]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp size
  have edge (u : α) (h : u ∈ ({a,b} : Finset α)) : u ∈ D ∧ E x u ∧ E y u := by
    rw [← eq] at h
    obtain ⟨uy,m⟩ := mem_erase.mp h
    obtain ⟨ux,mu⟩ := mem_erase.mp m
    have ax : u ∈ D.filter (E x) := by rwa [rim_four_link irr hd reg hx hy yx no]
    have ay : u ∈ D.filter (E y) := by
      rw [rim_four_link irr hd reg hy hx yx.symm rev]
      exact mem_erase.mpr ⟨ux,mem_erase.mpr ⟨uy,mu⟩⟩
    exact ⟨mu,(mem_filter.mp ax).2,(mem_filter.mp ay).2⟩
  obtain ⟨ha,xa,ya⟩ := edge a (by simp)
  obtain ⟨hb,xb,yb⟩ := edge b (by simp)
  have ax := sym _ _ xa
  have ay := sym _ _ ya
  have bx := sym _ _ xb
  have by' := sym _ _ yb
  have xa' : x ≠ a := by rintro rfl; exact irr _ xa
  have ya' : y ≠ a := by rintro rfl; exact irr _ ya
  have xb' : x ≠ b := by rintro rfl; exact irr _ xb
  have yb' : y ≠ b := by rintro rfl; exact irr _ yb
  have missing : ¬ E a b := by
    have sub : ({x,y} : Finset α) ⊆ D.filter (E a) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | h
      · exact mem_filter.mpr ⟨hx,ax⟩
      · rw [mem_singleton.mp h]
        exact mem_filter.mpr ⟨hy,ay⟩
    have all := eq_of_subset_of_card_le sub (by rw [reg _ ha,card_pair yx.symm])
    intro h
    have mem : b ∈ ({x,y} : Finset α) := all.symm ▸ (mem_filter.mpr ⟨hb,h⟩ : b ∈ D.filter (E a))
    simp [xb'.symm,yb'.symm] at mem
  have missing' : ¬ E b a := fun h => missing (sym _ _ h)
  let p (i : Fin 4) := if i = 0 then x else if i = 1 then a else if i = 2 then y else b
  have inj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [p,yx,yx.symm,ab,ab.symm,xa',xa'.symm,
      ya',ya'.symm,xb',xb'.symm,yb',yb'.symm]
  have sub : univ.image p ⊆ D := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    unfold p
    split_ifs <;> assumption
  have all := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj,card_univ,
    Fintype.card_fin,hd])
  refine ⟨p,inj,fun u => by rw [← all]; simp,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [p,irr,xa,ax,ya,ay,xb,bx,yb,by',missing,missing',no,rev]

theorem rim_order {d : ℕ} (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (hd : D.card = d) (lo : 3 ≤ d) (hi : d ≤ 4) (dense : 2 * D.card ≤ mass E D D)
    (bound : ∀ y ∈ D, (D.filter (E y)).card ≤ 2) :
    ∃ p : Fin d → α, Function.Injective p ∧ (∀ y, y ∈ D ↔ ∃ i, p i = y) ∧
      ∀ i j, E (p i) (p j) ↔ (i.val+1)%d = j.val ∨ (j.val+1)%d = i.val := by
  have reg := rim_regular dense bound
  rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
  · exact rim_three irr hd reg
  · exact rim_four sym irr hd reg

end TriangleFree.Graph.Visible
