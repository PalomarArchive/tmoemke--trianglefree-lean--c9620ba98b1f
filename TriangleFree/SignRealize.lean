-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignAugment

@[expose] public section

/-!
The common orientation of the enlarged matrix respects all prescribed
internal turns. To realize given component nets, flip whole components
independently. At most two odd sites per component suffice for this step.
-/
namespace TriangleFree.Signs
open Finset
variable {A C V : Type*} [Fintype V] {f : V → ℕ} {u w : V → ℤ}

theorem Net.opposite (hu : Net f u) (small : (univ.filter fun v => Odd (f v)).card ≤ 2)
    {x y : V} (hx : Odd (f x)) (hy : Odd (f y)) (ne : x ≠ y) :
    u y = -u x := by
  classical
  have eq : ∑ v ∈ ({y,x} : Finset _), u v = ∑ v, u v := by
    refine sum_subset (subset_univ _) ?_
    intro z _ h
    simp only [mem_insert,mem_singleton,not_or] at h
    apply hu.off
    intro hz
    exact h.1 (unique_companion small (mem_filter.mpr ⟨mem_univ _,hx⟩)
      (mem_filter.mpr ⟨mem_univ _,hz⟩) (mem_filter.mpr ⟨mem_univ _,hy⟩) (Ne.symm h.2) ne)
  rw [hu.balance,sum_insert (by simpa using ne.symm),sum_singleton] at eq
  exact eq_neg_of_add_eq_zero_left eq

theorem Net.flip (hu : Net f u) (hw : Net f w) (small : (univ.filter fun v => Odd (f v)).card ≤ 2) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ v, k * (-u v) = w v := by
  by_cases h : ∃ v, Odd (f v)
  · obtain ⟨v,hv⟩ := h
    have pivot : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ k * (-u v) = w v := by
      rcases hu.active v hv with e | e <;> rcases hw.active v hv with g | g <;>
        rw [e,g] <;> first | exact ⟨1,by decide,by decide⟩ | exact ⟨-1,by decide,by decide⟩
    obtain ⟨k,hk,eq⟩ := pivot
    refine ⟨k,hk,?_⟩
    intro x
    by_cases hx : Odd (f x)
    · by_cases ne : v = x
      · exact ne ▸ eq
      rw [hu.opposite small hv hx ne, hw.opposite small hv hx ne, ← eq, mul_neg]
    rw [hu.off x hx,hw.off x hx,neg_zero,mul_zero]
  · rw [not_exists] at h
    exact ⟨1,Or.inl rfl,fun x => by rw [hu.off x (h x),hw.off x (h x),neg_zero,mul_zero]⟩

variable [Fintype A] [Fintype C] [DecidableEq C] (π : A → C)
    (d : A → V → ℕ) (D : C → V → ℕ) (R : V → A → A → Prop)
    {B : V → C → C → Prop} {s : C → V → ℤ}

theorem realize (e : ∀ i, Even (∑ v, d i v)) (E : ∀ c, Even (∑ v, D c v))
    (eq : ∀ c v, D c v = ∑ i with π i = c, d i v)
    (small : ∀ c, (univ.filter fun v => Odd (D c v)).card ≤ 2)
    (hs : Labeling D B s)
    (hR : ∀ v, Prescription (R v)) (same : ∀ v i j, R v i j → π i = π j) :
    ∃ z, Labeling d R z ∧ ∀ c v, ∑ i with π i = c, z i v = s c v := by
  classical
  obtain ⟨t,ht⟩ := matrix_signs _ _ (aug_row π d D e E) (aug_col π d D eq) (inside_pairs R hR)
  have net (c : C) : Net (D c) (s c) := ⟨hs.active c,hs.off c,hs.row c⟩
  choose k unit flip using fun c => (take_net ht (.inr c)).flip (net c) (small c)
  let z (i : A) (v : V) := k (π i) * take π t (.inl i) v
  have group (c : C) (v : V) : ∑ i with π i = c, z i v = s c v := by
    rw [← flip c v,← take_sum ht c v,mul_sum]
    exact sum_congr rfl fun i hi => by unfold z; rw [(mem_filter.mp hi).2]
  refine ⟨z,⟨?_,?_,?_,?_,?_⟩,group⟩
  · intro i v h
    unfold z
    rcases unit (π i) with e | e <;> rcases (take_net ht (.inl i)).active v h with g | g <;>
      rw [e,g] <;> decide
  · intro i v h
    unfold z
    rw [(take_net ht (.inl i)).off v h,mul_zero]
  · intro i
    unfold z
    rw [← mul_sum,(take_net ht (.inl i)).balance,mul_zero]
  · intro v
    have col := hs.col v
    simp only [← group,sum_filter] at col
    rw [sum_comm] at col
    simpa only [sum_ite_eq,mem_univ,ite_true] using col
  · intro v i j hi hj p
    have hπ := same v i j p
    unfold z
    rw [take_turn ht v i j hi hj hπ p,hπ,mul_neg]

end TriangleFree.Signs
