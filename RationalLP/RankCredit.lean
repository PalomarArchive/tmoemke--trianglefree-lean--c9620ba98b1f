-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankCore

@[expose] public section

/-! The inverse of a contraction moves the witness in the direction of
the rounded row. Positive motion increases its pairing with the running
sum. Negative motion can only result from rounding, so each step needs
just a fixed allowance for this error. -/
namespace RationalLP.Strict
open Matrix Finset

variable {m N t : ℕ} {u v y : Fin m → ℤ} {z : Fin m → ℝ} {H : ℝ}

private theorem dot_cap {x w : Fin m → ℝ} {A B : ℝ}
    (hx : ∀ i, |x i| ≤ A) (hw : ∀ i, |w i| ≤ B) :
    |x ⬝ᵥ w| ≤ (m : ℝ) * (A * B) := by
  unfold dotProduct
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin m, A * B := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hx i) (hw i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
    _ = _ := by simp

private theorem scale_room (hm : 0 < m) (hN : 0 < N) (ht : t ≤ N^2) :
    0 < (denom m N : ℝ) ∧
    8 * (scale m N : ℝ) * m * cap m N ≤ denom m N ∧
    8 * (scale m N : ℝ) * t * (8 * m) ≤ denom m N ∧
    2 * (m : ℝ) * (scale m N : ℝ)^2 ≤ denom m N := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht' : (t : ℝ) ≤ (N : ℝ)^2 := by exact_mod_cast ht
  refine ⟨by unfold denom block scale; positivity, ?_, ?_, ?_⟩
  · have eq : (denom m N : ℝ) = 4 * (8 * (scale m N : ℝ) * m * cap m N) := by
      unfold denom block cap
      push_cast
      ring
    rw [eq]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · calc
      _ ≤ 8 * (scale m N : ℝ) * (N : ℝ)^2 * (8 * m) := by gcongr
      _ ≤ 8 * (m : ℝ)^2 * (8 * (scale m N : ℝ) * (N : ℝ)^2 * (8 * m)) :=
        le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by
        unfold denom block scale
        push_cast
        ring
  · calc
      _ ≤ (32 * (m : ℝ) * N) * (2 * (m : ℝ) * (scale m N : ℝ)^2) :=
        le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by
        unfold denom block
        push_cast
        ring

/-- Neither a large pairing nor the cumulative rounding allowance can
make any one coordinate exceed twice its initial bound. -/
theorem credit_bound (hm : 0 < m) (hN : 0 < N) (ht : t ≤ N^2) (hH : 0 < H)
    (hy : ∀ i, |castRow y i| ≤ (cap m N : ℝ)) (h : credit N t H y z) :
    ∀ j, |z j| ≤ 2*H := by
  obtain ⟨i,_,top⟩ := (univ : Finset (Fin m)).exists_max_image (fun j => |z j|)
    ⟨⟨0,hm⟩,mem_univ _⟩
  intro j
  apply (top j (mem_univ _)).trans
  obtain ⟨hd,h1,h2,_⟩ := scale_room hm hN ht
  have dp := (le_abs_self _).trans (dot_cap (fun j => top j (mem_univ _)) hy)
  have e : |z i| - H ≤ 2 * (scale m N : ℝ) / denom m N *
      (m * (|z i| * cap m N) + (t : ℝ) * (8 * m * H)) := by
    have e' := mul_le_mul_of_nonneg_left dp
      (show 0 ≤ 2 * (scale m N : ℝ) / denom m N by positivity)
    linarith only [e',h i]
  rw [div_mul_eq_mul_div, le_div_iff₀ hd] at e
  apply le_of_mul_le_mul_left _ hd
  linarith only [e, mul_le_mul_of_nonneg_right h1 (abs_nonneg (z i)),
    mul_le_mul_of_nonneg_right h2 hH.le, mul_nonneg hd.le hH.le]

private theorem movement {D K Q B A w δ : ℝ} (hd : 0 < D) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hq : 2*Q ≤ D) (hb : 2*|B| ≤ D) (he : δ*(D-Q) = w) (hw : -2*A ≤ w) :
    |δ| * K ≤ 2*K/D * (δ*(D+B)+8*A) := by
  have p : D*|δ| ≤ 2 * (δ*(D+B)+8*A) := by
    rcases le_total 0 δ with h|h
    · rw [abs_of_nonneg h]
      have h' : 0 ≤ D + 2*B := by linarith only [hb,neg_le_abs B]
      linarith only [mul_nonneg h h', ha]
    · rw [abs_of_nonpos h]
      have h' : 2*B ≤ D := by linarith only [hb, le_abs_self B]
      linarith only [mul_le_mul_of_nonpos_left h' h, mul_le_mul_of_nonpos_left hq h, he, hw]
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right p hk]

private theorem round_pairing (hz : ∀ i, |z i| ≤ 2*H) (r : Rounded N u v)
    (pos : 0 < z ⬝ᵥ castRow u) : -2*((m : ℝ)*H) ≤ z ⬝ᵥ castRow v := by
  obtain ⟨c,hc,approx⟩ := r.approx
  have err := dot_cap hz
    (show ∀ i, |(castRow v - c • castRow u) i| ≤ 1 from approx)
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at err
  linarith only [(abs_le.mp err).1, mul_pos hc pos]

/-- Accounting for one contraction. The proof applies to every strict witness
for the row returned by the optimization oracle, including after rounding. -/
theorem credit_step (hm : 0 < m) (hN : 0 < N) (ht : t ≤ N^2) (hH : 0 < H)
    (hy : ∀ i, |castRow y i| ≤ (cap m N : ℝ)) (h : credit N t H y z) (r : Rounded N u v)
    (pos : 0 < z ⬝ᵥ castRow u) : credit N (t+1) H (y+v) (expand N v *ᵥ z) := by
  let D : ℝ := denom m N
  let K : ℝ := scale m N
  let Q := castRow v ⬝ᵥ castRow v
  let B := castRow v ⬝ᵥ castRow y
  let δ := (D-Q)⁻¹ * (z ⬝ᵥ castRow v)
  have hv (i) : |castRow v i| ≤ K := by
    unfold castRow K
    exact_mod_cast r.bound i
  obtain ⟨hd,h1,_,h2⟩ := scale_room hm hN ht
  have hq : 2*Q ≤ D := by
    unfold Q D
    unfold K at hv
    linarith only [(le_abs_self _).trans (dot_cap hv hv),h2]
  have hb : 2*|B| ≤ D := by
    unfold B D
    unfold K at hv
    linarith only [dot_cap hv hy,h1,abs_nonneg (castRow v ⬝ᵥ castRow y)]
  have he : δ * (D-Q) = z ⬝ᵥ castRow v := by
    have ne : D-Q ≠ 0 := by
      change 0 < D at hd
      linarith only [hd,hq]
    unfold δ
    rw [mul_right_comm,inv_mul_cancel₀ ne,one_mul]
  have update : expand N v *ᵥ z = z + δ • castRow v := by
    rw [expand,add_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,dotProduct_comm (castRow v) z]
    ext i
    change z i + (D-Q)⁻¹ * (castRow v i * (z ⬝ᵥ castRow v)) = z i + δ * castRow v i
    unfold δ
    ring
  have pairing : (expand N v *ᵥ z) ⬝ᵥ castRow (y+v) = z ⬝ᵥ castRow y + δ*(D+B) := by
    have add : castRow (y+v) = castRow y + castRow v := by ext; simp [castRow]
    rw [update,add,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_add,smul_eq_mul]
    unfold Q at he
    unfold B
    linarith only [he]
  have loss := round_pairing (credit_bound hm hN ht hH hy h) r pos
  have move := movement hd (show 0 ≤ K by unfold K; positivity) (by positivity) hq hb he loss
  intro j
  rw [pairing,update,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have cost := (mul_le_mul_of_nonneg_left (hv j) (abs_nonneg δ)).trans move
  unfold K at cost
  unfold D
  linarith only [h j,cost]

end RationalLP.Strict
