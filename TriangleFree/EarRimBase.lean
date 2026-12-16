-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleMass
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
A link of order three or four that attains the upper degree bound in
total must attain it at every point. At order four each point has a
unique non-neighbor other than itself.
-/
namespace TriangleFree.Graph.Visible
open scoped Classical
open Finset
variable {α : Type*} {E : α → α → Prop} {D : Finset α}

theorem rim_regular (dense : 2 * D.card ≤ mass E D D)
    (bound : ∀ y ∈ D, (D.filter (E y)).card ≤ 2) :
    ∀ y ∈ D, (D.filter (E y)).card = 2 := by
  intro y hy
  refine le_antisymm (bound y hy) (le_of_not_gt fun h => ?_)
  have lt : mass E D D < ∑ _ ∈ D, 2 := sum_lt_sum bound ⟨y,hy,h⟩
  exact dense.not_gt (by simpa [Nat.mul_comm] using lt)

theorem rim_three (irr : ∀ x, ¬ E x x) (hd : D.card = 3)
    (reg : ∀ y ∈ D, (D.filter (E y)).card = 2) :
    ∃ p : Fin 3 → α, Function.Injective p ∧ (∀ y, y ∈ D ↔ ∃ i, p i = y) ∧
      ∀ i j, E (p i) (p j) ↔ (i.val+1)%3 = j.val ∨ (j.val+1)%3 = i.val := by
  let e := (D.equivFinOfCardEq hd).symm
  let p := fun i => (e i).val
  have inj : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have cyclic : ∀ i j : Fin 3, i ≠ j ↔ (i.val+1)%3 = j.val ∨ (j.val+1)%3 = i.val := by decide
  refine ⟨p,inj,fun y => ⟨?_,?_⟩,?_⟩
  · intro hy
    exact ⟨e.symm ⟨y,hy⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro i j
    rw [← cyclic]
    constructor
    · rintro h rfl
      exact irr _ h
    · intro h
      have sub : D.filter (E (p i)) ⊆ D.erase (p i) := by
        intro a ha
        obtain ⟨m,hp⟩ := mem_filter.mp ha
        exact mem_erase.mpr ⟨by rintro rfl; exact irr _ hp,m⟩
      have eq := eq_of_subset_of_card_le sub (by
        rw [card_erase_of_mem (e i).property,hd,reg _ (e i).property])
      exact (mem_filter.mp (eq.symm ▸ (mem_erase.mpr ⟨(inj.ne h).symm,(e j).property⟩ :
        p j ∈ D.erase (p i)) : p j ∈ D.filter (E (p i)))).2

variable [DecidableEq α]

theorem rim_missing (hd : D.card = 4) (reg : ∀ y ∈ D, (D.filter (E y)).card = 2)
    {x : α} (hx : x ∈ D) : ∃ y ∈ D, y ≠ x ∧ ¬ E x y := by
  have small : (D.filter (E x)).card < (D.erase x).card := by
    rw [card_erase_of_mem hx,hd,reg _ hx]
    decide
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨ne,mem⟩ := mem_erase.mp hy
  exact ⟨y,mem,ne,fun h => out (mem_filter.mpr ⟨mem,h⟩)⟩

theorem rim_four_link (irr : ∀ x, ¬ E x x) (hd : D.card = 4)
    (reg : ∀ y ∈ D, (D.filter (E y)).card = 2)
    {x y : α} (hx : x ∈ D) (hy : y ∈ D) (ne : y ≠ x) (no : ¬ E x y) :
    D.filter (E x) = (D.erase x).erase y := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨mem,h⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨fun eq => no (eq ▸ h),
      mem_erase.mpr ⟨fun eq => irr x (eq ▸ h),mem⟩⟩
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hy⟩ : y ∈ D.erase x),
    card_erase_of_mem hx,hd,reg _ hx]

end TriangleFree.Graph.Visible
