-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftCasesUnit
public import TriangleFree.ShiftBase

@[expose] public section

/-! Classify a conformal two-unit integral shift. A missing partner is
possible only if the even-input parity test does not apply. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {z : Vec n} {i : Fin n}

theorem shift_residual (step : Step z) (lt : z i < 0) :
    z + slot i = 0 ∨ (∃ j, z + slot i = -slot j) ∨ ∃ j, z + slot i = slot j := by
  apply signed_slot
  · intro j
    obtain ⟨t,ht⟩ := step.1 j
    by_cases hj : j = i
    · exact ⟨t+1,by simp [slot,hj.symm,ht]⟩
    · exact ⟨t,by simp [slot,hj,ht]⟩
  have neg : z i ≤ -1 := by
    obtain ⟨t,rfl'⟩ := step.1 i
    rw [rfl'] at lt ⊢
    have l : t < 0 := by exact_mod_cast lt
    exact_mod_cast (show t ≤ -1 by omega)
  have eq (v : Fin n) : |(z + slot i) v| = |z v| - slot i v := by
    by_cases h : v = i
    · subst v
      simp only [Pi.add_apply,slot,ite_true,abs_of_neg lt,
        abs_of_nonpos (show z i + 1 ≤ 0 by linarith)]
      ring
    · simp [slot,h]
  simp only [eq,sum_sub_distrib,slot_sum]
  linarith [step.2]

theorem no_partner_odd (eq : z + slot i = 0) : ¬ EvenStep z := by
  rintro ⟨t,ht⟩
  have e : (∑ v, (z + slot i) v) = 0 := by rw [eq]; simp
  simp only [Pi.add_apply,sum_add_distrib,ht,slot_sum] at e
  have odd : 2 * t + 1 = 0 := by exact_mod_cast e
  omega

theorem fits_neg {r s : Vec n} (f : Fits z (s-r)) (lt : z i < 0) :
    s i - r i ≤ z i := by
  have le := (f i).1
  simp only [Pi.sub_apply] at le
  exact (min_le_iff.mp le).resolve_left (not_le_of_gt lt)

theorem fits_pos {r s : Vec n} (f : Fits z (s-r)) (lt : 0 < z i) :
    z i ≤ s i - r i := by
  have le := (f i).2
  simp only [Pi.sub_apply] at le
  exact (le_max_iff.mp le).resolve_left (not_le_of_gt lt)

namespace Model
variable {m : ℕ} {G : Graph n m} {β : Type}

theorem jump_of_step (P : Model G β)
    (h : ∀ {i : Fin n} {r s : Vec n} {x y : Word m × β},
      (∀ v, ∃ t : ℕ, r v = t) → (∀ v, ∃ t : ℕ, s v = t) → s i < r i →
      P.Valid r x → P.Valid s y → ∃ z, Step z ∧ z i < 0 ∧ Fits z (s-r) ∧
        (Pairable r → Pairable s → EvenStep z) ∧ P.Output x y r s (r+z) (s-z)) :
    P.Jump := by
  intro i r s x y hr hs lt hx hy
  obtain ⟨z,step,neg,fits,par,out⟩ := h hr hs lt hx hy
  rcases shift_residual step neg with eq | ⟨j,eq⟩ | ⟨j,eq⟩
  · right; right; right
    refine ⟨fun both => no_partner_odd eq (par both.1 both.2),?_⟩
    have zero := eq_neg_of_add_eq_zero_left eq
    rw [zero,sub_neg_eq_add,← sub_eq_add_neg] at out
    exact out
  · have eq' : z = -(slot i + slot j) := by
      rw [eq_sub_iff_add_eq.mpr eq]
      funext v; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [eq',sub_neg_eq_add,← sub_eq_add_neg] at out
    by_cases he : j = i
    · subst j
      have le := fits_neg fits neg
      rw [eq'] at le
      simp [slot] at le
      exact .inl ⟨by linarith,out⟩
    · have off : z j < 0 := by norm_num [eq',slot,he]
      exact .inr (.inl ⟨j,he,by linarith [fits_neg fits off],out⟩)
  · have ne : j ≠ i := by
      intro he
      subst j
      have val : z i + slot i i = slot i i := congrFun eq i
      linarith
    have eq' : z = slot j - slot i := eq_sub_iff_add_eq.mpr eq
    have pos : 0 < z j := by norm_num [eq',slot,ne]
    refine .inr (.inr (.inl ⟨j,by linarith [fits_pos fits pos],?_⟩))
    rw [eq'] at out
    convert out using 1 <;> (funext v; simp only [Pi.add_apply,Pi.sub_apply]; ring)

end Model
end TriangleFree.Forest
