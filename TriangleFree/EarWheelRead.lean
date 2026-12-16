-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarWheelTest

@[expose] public section

/-! Read the internal degree list of a wheel using its rim enumeration. -/
namespace TriangleFree.Graph.Visible.Wheel
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α] {d : ℕ} {P Q : α → α → Bool} {E : α → α → Prop}
    {S : Finset α} {x : α} {p : Fin d → α}

omit [DecidableEq α] in
theorem count_sum (P : α → α → Bool) (E : α → α → Prop) (S : Finset α) (a : α) :
    count P E S a = ∑ y ∈ S.filter (E a), (P a y).toNat := by
  have eq (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp [eq,count,filter_filter]

omit [DecidableEq α] in
theorem exclusive (anti : ∀ a b, E a b → Q a b = !(P a b)) (S : Finset α) (a : α) :
    count P E S a + count Q E S a = (S.filter (E a)).card := by
  have inc : ∀ u v, E u v → Union P Q u v := by
    intro u v e
    unfold Union
    rw [anti _ _ e]
    cases P u v <;> simp
  have zero : S.filter (common P Q E a) = ∅ := by
    apply filter_eq_empty_iff.mpr
    rintro y _ ⟨e,h,g⟩
    simp [anti _ _ e,h] at g
  exact (count_identity inc S a).trans (by rw [zero,card_empty,add_zero])

theorem hub_degree (irr : ∀ a, ¬ E a a)
    (set : S = insert x (univ.image p)) (hub : ∀ i, E x (p i))
    (inj : Function.Injective p) (P : α → α → Bool) :
    count P E S x = ∑ i, (P x (p i)).toNat ∧ (S.filter (E x)).card = d := by
  have eq : S.filter (E x) = univ.image p := by
    ext y
    rw [mem_filter,set,mem_insert]
    constructor
    · rintro ⟨rfl | h,e⟩
      · exact (irr _ e).elim
      · exact h
    · intro h
      refine ⟨.inr h,?_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hub i
  rw [count_sum,eq,sum_image inj.injOn,card_image_of_injective _ inj,card_univ,
    Fintype.card_fin]
  exact ⟨rfl,rfl⟩

theorem rim_degree (sym : ∀ a b, E a b → E b a)
    (lo : 3 ≤ d) (hi : d ≤ 4) (set : S = insert x (univ.image p))
    (hub : ∀ i, E x (p i)) (inj : Function.Injective p) (avoid : ∀ i, p i ≠ x)
    (rim : ∀ i j, E (p i) (p j) ↔ Adj i j) (ps : ∀ a b, P a b = P b a) (i : Fin d) :
    count P E S (p i) = degree (fun j => P x (p j)) (fun j => P (p j) (p (succ j))) i ∧
      (S.filter (E (p i))).card = 3 := by
  obtain ⟨ne,succ_pred,adj⟩ := (geometry lo hi).1 i
  have eq : S.filter (E (p i)) = {x, p (succ i), p (pred i)} := by
    ext y
    rw [mem_filter,set,mem_insert,mem_insert,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl | h,e⟩
      · exact .inl rfl
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact .inr (((adj j).mp ((rim i j).mp e)).imp (congrArg p) (congrArg p))
    · rintro (rfl | rfl | rfl)
      · exact ⟨.inl rfl,sym _ _ (hub i)⟩
      · exact ⟨.inr (mem_image_of_mem _ (mem_univ _)),(rim _ _).mpr ((adj _).mpr (.inl rfl))⟩
      · exact ⟨.inr (mem_image_of_mem _ (mem_univ _)),(rim _ _).mpr ((adj _).mpr (.inr rfl))⟩
  have sep : p (succ i) ∉ ({p (pred i)} : Finset α) :=
    fun h => ne (inj (mem_singleton.mp h)).symm
  have top : x ∉ ({p (succ i), p (pred i)} : Finset α) := by
    simp [Ne.symm (avoid _)]
  rw [count_sum,eq,sum_insert top,sum_insert sep,sum_singleton,card_insert_of_notMem top,
    card_insert_of_notMem sep,card_singleton,degree,succ_pred,ps (p i) x,ps (p i) (p (pred i)),
    add_assoc]
  exact ⟨rfl,rfl⟩

end TriangleFree.Graph.Visible.Wheel
