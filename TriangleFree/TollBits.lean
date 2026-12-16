-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TollBase
public import TriangleFree.OccupyBits
public import TriangleFree.ShiftCases

@[expose] public section

/-! Lift a conformal two-unit change of vertex loads to a flip of two
specified positions. Separating the first position before comparing
the sums also covers two changes at the same vertex. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ} {f : Fin l → Fin n} {A B : Word l} {i j : Fin l} {z : Vec n}

theorem bit_except {v : Fin n}
    (lt : load f A v - slot (f i) v * bit (A i) <
      load f B v - slot (f i) v * bit (B i)) :
    ∃ j, j ≠ i ∧ f j = v ∧ A j = false ∧ B j = true := by
  unfold load at lt
  rw [← add_sum_erase _ (fun j => slot (f j) v * bit (A j)) (mem_univ i),
    ← add_sum_erase _ (fun j => slot (f j) v * bit (B j)) (mem_univ i),
    add_sub_cancel_left,add_sub_cancel_left] at lt
  by_contra! no
  apply lt.not_ge
  refine sum_le_sum fun j hj => ?_
  by_cases eq : f j = v
  · have h := no j (mem_erase.mp hj).1 eq
    cases aj : A j <;> cases bj : B j <;> norm_num [slot,eq,bit]
    exact h aj bj
  · simp [slot,Ne.symm eq]

theorem flip_pair_load (hi : A i ≠ B i) (hj : A j ≠ B j) (ji : j ≠ i)
    (change : bitDelta f A B i + bitDelta f A B j = z) :
    load f (flip A i j) = load f A - z ∧ load f (flip B i j) = load f B + z := by
  have moves : Changed (bitTag A B) A B (flip A i j) (flip B i j) {i,j} {i,j} := by
    constructor
    · intro a same
      have ai : a ≠ i := fun e => hi (e ▸ same)
      have aj : a ≠ j := fun e => hj (e ▸ same)
      simp [flip,ai,aj]
    · intro k a mem
      obtain ⟨rfl,_⟩ := (bitTag_iff _ _ _ _).mp mem
      by_cases h : a = i ∨ a = j
      · simp [flip,h]
      · simp [flip,h]
  have result := bitDelta_changed f moves
  rw [sum_pair ji.symm,change] at result
  exact result

theorem partner (ai : A i = false) (bi : B i = true) (step : Forest.Step z)
    (even : EvenStep z) (fits : Fits z (load f A - load f B)) (neg : z (f i) < 0) :
    ∃ j, j ≠ i ∧ A j ≠ B j ∧ load f (flip A i j) = load f A - z ∧
      load f (flip B i j) = load f B + z := by
  have hi : A i ≠ B i := by simp [ai,bi]
  rcases shift_residual step neg with eq|⟨v,eq⟩|⟨v,eq⟩
  · exact (no_partner_odd eq even).elim
  · have zv : z v + slot (f i) v = -slot v v := congrFun eq v
    have unit : slot v v = 1 := by simp [slot]
    have lt : z v < 0 := by linarith only [zv,unit,slot_nonneg (f i) v]
    obtain ⟨j,ji,fj,aj,bj⟩ := bit_except (f := f) (i := i) (v := v) (A := A) (B := B) (by
      simp only [ai,bi,bit,ite_true,Bool.false_eq_true,ite_false]
      linarith only [fits_neg fits lt,zv,unit])
    have hj : A j ≠ B j := by simp [aj,bj]
    refine ⟨j,ji,hj,flip_pair_load hi hj ji ?_⟩
    rw [eq_sub_iff_add_eq.mpr eq]
    funext w
    simp [bitDelta,ai,bi,aj,bj,fj,bit]
    ring
  · have ne : v ≠ f i := by
      rintro rfl
      have h : z (f i) + slot (f i) (f i) = slot (f i) (f i) := congrFun eq (f i)
      linarith
    have pos : 0 < z v := by norm_num [eq_sub_iff_add_eq.mpr eq,slot,ne]
    obtain ⟨j,ji,fj,bj,aj⟩ := bit_except (f := f) (i := i) (v := v) (A := B) (B := A) (by
      simp only [slot,ite_eq_right ne,zero_mul,sub_zero]
      linarith only [fits_pos fits pos,pos])
    have hj : A j ≠ B j := by simp [aj,bj]
    refine ⟨j,ji,hj,flip_pair_load hi hj ji ?_⟩
    rw [eq_sub_iff_add_eq.mpr eq]
    funext w
    simp [bitDelta,ai,bi,aj,bj,fj,bit]
    ring

theorem partner_zero (ai : A i = false) (bi : B i = true)
    (le : load f B (f i) ≤ load f A (f i)) :
    ∃ j, j ≠ i ∧ A j ≠ B j ∧ load f (flip A i j) = load f A ∧
      load f (flip B i j) = load f B := by
  obtain ⟨j,ji,fj,bj,aj⟩ := bit_except (f := f) (i := i) (v := f i) (A := B) (B := A) (by
    simp [slot,bit,ai,bi]
    linarith)
  have hi : A i ≠ B i := by simp [ai,bi]
  have hj : A j ≠ B j := by simp [aj,bj]
  have change : bitDelta f A B i + bitDelta f A B j = 0 := by
    funext w
    simp [bitDelta,ai,bi,aj,bj,fj,bit]
  exact ⟨j,ji,hj,by simpa using flip_pair_load hi hj ji change⟩

end TriangleFree.Forest.Tag
