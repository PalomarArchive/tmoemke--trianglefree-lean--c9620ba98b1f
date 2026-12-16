-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftCases
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! A polynomial index for the integral changes of at most two units.
The sign true adds a unit and false removes one. Both slots can name
the same position, including with the same sign. -/
namespace TriangleFree.Forest
variable {n : ℕ}

abbrev Profile (n : ℕ) := Option (Fin n × Bool) × Option (Fin n × Bool)

def Profile.unit : Option (Fin n × Bool) → Vec n
  | none => 0
  | some (i,true) => slot i
  | some (i,false) => -slot i

def Profile.shift (p : Profile n) : Vec n := Profile.unit p.1 + Profile.unit p.2

theorem profile_card (n : ℕ) : Fintype.card (Profile n) = (2*n+1)^2 := by
  simp only [Profile,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
  ring

theorem Step.profile {z : Vec n} (h : Step z) : ∃ p : Profile n, p.shift = z := by
  by_cases zero : ∀ i, z i = 0
  · exact ⟨(none,none),by rw [show z = 0 from funext zero]; exact add_zero _⟩
  push Not at zero
  obtain ⟨i,hi⟩ := zero
  rcases lt_or_gt_of_ne hi with neg|pos
  · rcases shift_residual h neg with eq | ⟨j,eq⟩ | ⟨j,eq⟩
    · exact ⟨(none,some (i,false)), by simpa only [Profile.shift,Profile.unit,sub_eq_add_neg] using (eq_sub_iff_add_eq.mpr eq).symm⟩
    · exact ⟨(some (j,false),some (i,false)), by simpa only [Profile.shift,Profile.unit,sub_eq_add_neg] using (eq_sub_iff_add_eq.mpr eq).symm⟩
    · exact ⟨(some (j,true),some (i,false)), by simpa only [Profile.shift,Profile.unit,sub_eq_add_neg] using (eq_sub_iff_add_eq.mpr eq).symm⟩
  have inv : Step (-z) := by
    refine ⟨fun v => ?_,by simpa only [Pi.neg_apply,abs_neg] using h.2⟩
    obtain ⟨t,ht⟩ := h.1 v
    exact ⟨-t,by simp [ht]⟩
  have lt : (-z) i < 0 := neg_neg_of_pos pos
  rcases shift_residual inv lt with eq | ⟨j,eq⟩ | ⟨j,eq⟩
  · refine ⟨(none,some (i,true)),?_⟩
    change 0 + slot i = z
    rw [zero_add]
    exact (neg_add_eq_zero.mp eq).symm
  · refine ⟨(some (j,true),some (i,true)),?_⟩
    change slot j + slot i = z
    rw [← neg_inj,neg_add,← eq,add_neg_cancel_right]
  · refine ⟨(some (j,false),some (i,true)),?_⟩
    change -slot j + slot i = z
    rw [← neg_inj,neg_add,neg_neg,← eq,add_neg_cancel_right]

end TriangleFree.Forest
