-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleLayer
public import TriangleFree.VisibleSat

@[expose] public section

/-! Common edges consume two units. Six is the total budget for
unused incidences and the extra copies of common edges combined. -/
namespace TriangleFree.Graph.Visible

open scoped Classical
noncomputable section

variable {α : Type*}

def count (P : α → α → Bool) (R : α → α → Prop) (S : Finset α) (x : α) : ℕ :=
  (S.filter (fun y => R x y ∧ P x y = true)).card

def multi (P Q : α → α → Bool) (R : α → α → Prop) (S : Finset α) (x : α) :=
  count P R S x + count Q R S x

def common (P Q : α → α → Bool) (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∧ P x y = true ∧ Q x y = true

variable {P Q : α → α → Bool} {R : α → α → Prop} {S : Finset α}

theorem count_identity (inc : ∀ x y, R x y → Union P Q x y) (S : Finset α) (x : α) :
    multi P Q R S x = (S.filter (R x)).card + (S.filter (common P Q R x)).card := by
  let A := S.filter fun y => R x y ∧ P x y = true
  let B := S.filter fun y => R x y ∧ Q x y = true
  have e : A ∪ B = S.filter (R x) := by
    ext y
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨a,b,_⟩|⟨a,b,_⟩) <;> exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact (inc x y b).imp (fun h => ⟨a,b,h⟩) (fun h => ⟨a,b,h⟩)
  have f : A ∩ B = S.filter (common P Q R x) := by
    ext y
    simp [A,B,common,and_assoc,and_left_comm,and_comm]
  rw [← e,← f,Finset.card_union_add_card_inter]
  rfl

theorem total_multi (inc : ∀ x y, R x y → Union P Q x y) (S : Finset α) :
    ∑ x ∈ S, multi P Q R S x = mass R S S + mass (common P Q R) S S := by
  simp only [count_identity inc,Finset.sum_add_distrib,mass]

variable [Fintype α]

theorem count_bound (A : Good P) (R : α → α → Prop) (S : Finset α) (x : α) :
    count P R S x ≤ 2 := by
  let U := S.filter (fun y => R x y ∧ P x y = true)
  have e : ∑ y ∈ U, bit (P x y) = (U.card : ℚ) := by
    calc
      _ = ∑ _y ∈ U, (1 : ℚ) :=
        Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2.2]; rfl
      _ = _ := by simp
  have l := (subset_sum P x U).trans (A.small x)
  rw [e] at l
  exact_mod_cast l

theorem multi_bound (A : Good P) (B : Good Q) (R : α → α → Prop) (S : Finset α)
    (x : α) : multi P Q R S x ≤ 4 :=
  Nat.add_le_add (count_bound A R S x) (count_bound B R S x)

theorem deficit_bound (A : Good P) (B : Good Q) (inc : ∀ x y, R x y → Union P Q x y)
    (dense : 4 * S.card ≤ mass R S S + 6) :
    (∑ x ∈ S, (4 - multi P Q R S x)) + mass (common P Q R) S S ≤ 6 := by
  have e : (∑ x ∈ S, (4 - multi P Q R S x)) + ∑ x ∈ S, multi P Q R S x = 4 * S.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, 4 :=
        Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (multi_bound A B R S x)
      _ = _ := by simp [Nat.mul_comm]
  rw [total_multi inc] at e
  omega

end
end TriangleFree.Graph.Visible
