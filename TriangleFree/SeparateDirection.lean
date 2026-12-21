-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SeparateCramer
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Scale a direction into the unit box. A vertex of this clipped cone
with positive objective furnishes a short integral direction. -/
namespace TriangleFree.Strong
open Finset

variable {ι : Type} [Fintype ι] {m : ℕ}

theorem shortDirection (A : ι → Fin m → ℤ) (ha : ∀ i j, |A i j| ≤ 1)
    (t w : Fin m → ℝ) (hw : ∀ i, castRow (A i) ⬝ᵥ w ≤ 0) (ht : 0 < t ⬝ᵥ w) :
    ∃ p : Fin m → ℤ, (∀ j, |p j| ≤ (m.factorial : ℤ)) ∧
      (∀ i, castRow (A i) ⬝ᵥ castRow p ≤ 0) ∧ 0 < t ⬝ᵥ castRow p := by
  classical
  let I := ι ⊕ Fin m × Bool
  let C : I → Fin m → ℤ := Sum.elim A fun z j =>
    if z.1 = j then (if z.2 then 1 else -1) else 0
  let b : I → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hc (i : I) (j : Fin m) : |C i j| ≤ (↑(1 : ℕ) : ℤ) := by
    rcases i with i|⟨k,s⟩
    · simpa only [C,Sum.elim_inl,Nat.cast_one] using ha i j
    · by_cases eq : k = j <;> cases s <;> simp [C,eq]
  have hb (i : I) : |b i| ≤ (↑(1 : ℕ) : ℤ) := by cases i <;> simp [b]
  have unit (j : Fin m) (s : Bool) (v : Fin m → ℝ) :
      castRow (C (.inr (j,s))) ⬝ᵥ v = if s then v j else -v j := by
    simp [C,castRow,dotProduct,ite_mul]
  have block (v : Fin m → ℝ) (ne : v ≠ 0) : ∃ i, 0 < castRow (C i) ⬝ᵥ v := by
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact ne (funext h)
    rcases lt_or_gt_of_ne hj with h|h
    · exact ⟨.inr (j,false),by simpa only [unit,Bool.false_eq_true,ite_false] using neg_pos.mpr h⟩
    · exact ⟨.inr (j,true),by simpa only [unit,ite_true] using h⟩
  let D := 1 + ∑ j, |w j|
  have pos : 0 < D := by unfold D; positivity
  have init (i : I) : castRow (C i) ⬝ᵥ (D⁻¹ • w) ≤ (b i : ℝ) := by
    rcases i with i|⟨j,s⟩
    · rw [dotProduct_smul,smul_eq_mul]
      change D⁻¹ * (castRow (A i) ⬝ᵥ w) ≤ ((0 : ℤ) : ℝ)
      rw [Int.cast_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr pos).le (hw i)
    · have h : |w j| ≤ D :=
        (single_le_sum (f:=fun i => |w i|) (fun i _ => abs_nonneg _) (mem_univ j)).trans
          (le_add_of_nonneg_left zero_le_one)
      rw [dotProduct_smul,smul_eq_mul,unit,inv_mul_le_iff₀ pos]
      change (if s then w j else -w j) ≤ D * ((1 : ℤ) : ℝ)
      rw [Int.cast_one,mul_one]
      split
      · exact (le_abs_self _).trans h
      · exact (neg_le_abs _).trans h
  have ini : 0 < t ⬝ᵥ (D⁻¹ • w) := by
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr pos) ht
  obtain ⟨x,hx,tx,ker⟩ := active (castRow ∘ C) (fun i => (b i : ℝ)) t block ⟨_,init,ini⟩
  let J := {i : I // castRow (C i) ⬝ᵥ x = b i}
  obtain ⟨p,r,hr,sol,bound⟩ := cramerBound (fun i : J => C i.val) (fun i => b i.val)
    (fun i => hc i.val) (fun i => hb i.val) x (fun i => i.property)
    (fun v hv => ker v (fun i hi => hv ⟨i,hi⟩))
  refine ⟨p,fun j => by simpa using bound j,fun i => ?_,?_⟩
  · have h : castRow (A i) ⬝ᵥ x ≤ ((0 : ℤ) : ℝ) := hx (.inl i)
    rw [Int.cast_zero] at h
    rw [sol,dotProduct_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le h
  · rw [sol,dotProduct_smul,smul_eq_mul]
    exact mul_pos hr tx

end TriangleFree.Strong
