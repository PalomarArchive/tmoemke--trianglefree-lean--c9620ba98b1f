-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubTheorem

@[expose] public section

/-! Each argument occurs once. Inside the tree it frees a slot, outside
it uses a slot for a spoke that has yet to be restored. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {ι : Type} [DecidableEq ι] (T : Finset (Fin n)) (f : ι → Fin n)

def changeSlot (i : Fin n) : Vec n := if i ∈ T then -slot i else slot i

def demand (A : Finset ι) : Vec n := del T + ∑ i ∈ A, changeSlot T (f i)

def FitsTree (A : Finset ι) : Prop := ∀ i ∈ T, (A.filter fun t => f t = i).card ≤ 2

omit [DecidableEq ι] in
theorem demand_apply (A : Finset ι) (i : Fin n) :
    demand T f A i = if i ∈ T then 2 - ((A.filter fun t => f t = i).card : ℚ)
      else ((A.filter fun t => f t = i).card : ℚ) := by
  have eq (t : ι) : changeSlot T (f t) i = if f t = i then
      (if i ∈ T then (-1:ℚ) else 1) else 0 := by
    by_cases h : f t = i
    · simp [changeSlot,slot,h,ite_apply]
    simp [changeSlot,slot,h,Ne.symm h,ite_apply]
  simp only [demand,Pi.add_apply,Finset.sum_apply,eq,← sum_filter,sum_const,nsmul_eq_mul]
  by_cases h : i ∈ T <;> simp [del,h,sub_eq_add_neg]

theorem demand_insert {A : Finset ι} {i : ι} (out : i ∉ A) :
    demand T f (insert i A) = demand T f A + changeSlot T (f i) := by
  rw [demand,demand,sum_insert out]
  ac_rfl

omit [DecidableEq ι] in
theorem FitsTree.sub {A B : Finset ι} (h : FitsTree T f A) (s : B ⊆ A) :
    FitsTree T f B :=
  fun i hi => (card_le_card (filter_subset_filter _ s)).trans (h i hi)

end TriangleFree.Forest
