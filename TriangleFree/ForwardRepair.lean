-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookForward

@[expose] public section

/-! A book is overloaded when the parity bit should be one and one
hub already has two spokes. Moving a lone spoke to the other hub
and clearing the bit preserves both terminal parities and every
tip load. The bonus at the new location limits the loss. -/
namespace TriangleFree.Forest.Model
open Finset
variable {α : Type} [DecidableEq α]

def spokePay (U V : Finset α) (X Y η θ : α → ℚ) : ℚ :=
  (∑ k ∈ U, X k) + (∑ k ∈ V, Y k) + (∑ k ∈ U \ V, η k) + (∑ k ∈ V \ U, θ k)

theorem ordinary_pay (U V : Finset α) (X Y η θ : α → ℚ)
    (nn : ∀ k ∈ U ∪ V, 0 ≤ η k ∧ 0 ≤ θ k) :
    (∑ k ∈ U, X k) + (∑ k ∈ V, Y k) ≤ spokePay U V X Y η θ := by
  have lu : 0 ≤ ∑ k ∈ U \ V, η k :=
    sum_nonneg fun k hk => (nn k (mem_union_left _ (mem_sdiff.mp hk).1)).1
  have lv : 0 ≤ ∑ k ∈ V \ U, θ k :=
    sum_nonneg fun k hk => (nn k (mem_union_right _ (mem_sdiff.mp hk).1)).2
  exact le_trans (le_add_of_nonneg_right lu) (le_add_of_nonneg_right lv)

theorem repair_left (U V : Finset α) (X Y η θ : α → ℚ) (q : ℚ)
    (hu : U.card = 2) (hv : V.card ≤ 1)
    (ok : ∀ k ∈ U ∪ V, 0 ≤ η k ∧ 0 ≤ θ k ∧ X k - (Y k + θ k) ≤ q/2) :
    ∃ U' V' : Finset α, U' ∪ V' = U ∪ V ∧ U' ∩ V' = U ∩ V ∧
      U'.card ≤ 2 ∧ V'.card ≤ 2 ∧ Even (U'.card + U.card + 1) ∧
      Even (V'.card + V.card + 1) ∧
      (∑ k ∈ U, X k) + (∑ k ∈ V, Y k) - q/2 ≤ spokePay U' V' X Y η θ := by
  obtain ⟨k,hk,out⟩ : ∃ k ∈ U, k ∉ V := by
    by_contra! h
    have := card_le_card (show U ⊆ V from fun k h' => h k h')
    omega
  have uc := card_erase_add_one hk
  have vc := card_insert_of_notMem out
  refine ⟨U.erase k,insert k V,?_,?_,by omega,by omega,?_,?_,?_⟩
  · ext t
    by_cases h : t = k <;> simp [h,hk,out]
  · ext t
    by_cases h : t = k <;> simp [h,hk,out]
  · rw [Nat.even_iff]
    omega
  · rw [Nat.even_iff]
    omega
  · have lu : 0 ≤ ∑ t ∈ U.erase k \ insert k V, η t :=
      sum_nonneg fun t ht =>
        (ok t (mem_union_left _ (mem_erase.mp (mem_sdiff.mp ht).1).2)).1
    have lv : θ k ≤ ∑ t ∈ insert k V \ U.erase k, θ t := by
      apply single_le_sum _ (show k ∈ insert k V \ U.erase k by simp)
      intro t ht
      rcases mem_insert.mp (mem_sdiff.mp ht).1 with rfl|ht
      · exact (ok _ (mem_union_left _ hk)).2.1
      · exact (ok _ (mem_union_right _ ht)).2.1
    unfold spokePay
    rw [← add_sum_erase _ X hk,sum_insert out]
    linarith only [lu,lv,(ok k (mem_union_left _ hk)).2.2]

theorem repair (U V : Finset α) (X Y η θ : α → ℚ) (q : ℚ)
    (_hu : U.card ≤ 2) (_hv : V.card ≤ 2)
    (over : U.card = 2 ∧ V.card ≤ 1 ∨ V.card = 2 ∧ U.card ≤ 1)
    (ok : ∀ k ∈ U ∪ V, 0 ≤ η k ∧ 0 ≤ θ k ∧
      X k - (Y k + θ k) ≤ q/2 ∧ Y k - (X k + η k) ≤ q/2) :
    ∃ U' V' : Finset α, U' ∪ V' = U ∪ V ∧ U' ∩ V' = U ∩ V ∧
      U'.card ≤ 2 ∧ V'.card ≤ 2 ∧ Even (U'.card + U.card + 1) ∧
      Even (V'.card + V.card + 1) ∧
      (∑ k ∈ U, X k) + (∑ k ∈ V, Y k) - q/2 ≤ spokePay U' V' X Y η θ := by
  rcases over with ⟨hu,hv⟩|⟨hv,hu⟩
  · exact repair_left U V X Y η θ q hu hv fun k hk =>
      ⟨(ok k hk).1,(ok k hk).2.1,(ok k hk).2.2.1⟩
  obtain ⟨V',U',union,inter,vc,uc,vp,up,le⟩ := repair_left V U Y X θ η q hv hu
    (by
      rw [union_comm]
      exact fun k hk => ⟨(ok k hk).2.1,(ok k hk).1,(ok k hk).2.2.2⟩)
  refine ⟨U',V',?_,?_,uc,vc,up,vp,?_⟩
  · rw [union_comm,union,union_comm]
  · rw [inter_comm,inter,inter_comm]
  · simpa only [spokePay,add_comm,add_assoc,add_left_comm] using le

end TriangleFree.Forest.Model
