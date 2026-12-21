-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankCore

@[expose] public section

/-! Scale a nonzero row to put its largest absolute coordinate at K,
then round down in each coordinate. Against a violated constraint the
new score can increase by at most the sum of the rounding errors.
This controls the squared norm throughout the iteration. -/
namespace RationalLP.Strict
open Finset

variable {m N t : ℕ} {u v y : Fin m → ℤ}

private theorem absFold (xs : List ℤ) (a : ℕ) :
    let b := xs.foldl (fun acc x => max acc x.natAbs) a
    a ≤ b ∧ (∀ x ∈ xs, x.natAbs ≤ b) ∧ (a = b ∨ ∃ x ∈ xs, x.natAbs = b) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨le,lo,hit⟩ := ih (max a x.natAbs)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) le,?_,?_⟩
    · intro y h
      rcases h with rfl | hy
      · exact Nat.le_trans (Nat.le_max_right _ _) le
      exact lo _ hy
    · rcases hit with h | ⟨y,hy,e⟩
      · by_cases eq : a = max a x.natAbs
        · exact .inl (eq.trans h)
        exact .inr ⟨x,.inl rfl,by omega⟩
      exact .inr ⟨y,.inr hy,e⟩

private theorem abs_le_maxAbs (u : Fin m → ℤ) (i : Fin m) : (u i).natAbs ≤ maxAbs u :=
  (absFold (List.ofFn u) 0).2.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem maxAbs_pos (ne : u ≠ 0) : 0 < (maxAbs u : ℤ) := by
  apply Decidable.byContradiction
  intro hb
  apply ne
  funext i
  have := abs_le_maxAbs u i
  change u i = 0
  omega

private theorem maxAbs_hit (ne : u ≠ 0) :
    ∃ i, u i = (maxAbs u : ℤ) ∨ u i = -(maxAbs u : ℤ) := by
  rcases (absFold (List.ofFn u) 0).2.2 with h | ⟨x,hx,e⟩
  · change 0 = maxAbs u at h
    have := maxAbs_pos ne
    omega
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  change (u i).natAbs = maxAbs u at e
  exact ⟨i,by rw [← e]; exact Int.natAbs_eq (u i)⟩

theorem roundRow_bound (N : ℕ) (u : Fin m → ℤ) (i : Fin m) :
    |roundRow N u i| ≤ (scale m N : ℤ) := by
  by_cases ne : u = 0
  · simp [ne,roundRow]
  have h : |u i| ≤ (maxAbs u : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (abs_le_maxAbs _ _)
  have hc : 0 ≤ (scale m N : ℤ) := by positivity
  have hd := maxAbs_pos ne
  obtain ⟨hl,hu⟩ := abs_le.mp h
  refine abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hd).mpr ?_,
    Int.ediv_le_of_le_mul hd (mul_le_mul_of_nonneg_left hu hc)⟩
  rw [neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hl hc

private theorem floor_error (k a d : ℤ) (hd : 0 < d) :
    |((k*a/d : ℤ) : ℝ) - (k : ℝ) / d * a| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have lo : ((k*a/d : ℤ) : ℝ) * d ≤ (k : ℝ) * a := by
    exact_mod_cast Int.ediv_mul_le (k*a) hd.ne'
  have hi : (k : ℝ) * a < (((k*a/d : ℤ) : ℝ)+1) * d := by
    exact_mod_cast (Int.ediv_lt_iff_lt_mul hd).mp (show k*a/d < k*a/d + 1 by omega)
  rw [div_mul_eq_mul_div, abs_le]
  exact ⟨by linarith [(div_lt_iff₀ hd').mpr hi], by linarith [(le_div_iff₀ hd').mpr lo]⟩

theorem roundRow_spec (hm : 0 < m) (hN : 0 < N) (ne : u ≠ 0) :
    Rounded N u (roundRow N u) := by
  have hd := maxAbs_pos ne
  have hk : 0 < (scale m N : ℤ) := by unfold scale; positivity
  refine ⟨roundRow_bound _ _, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := maxAbs_hit ne
    refine ⟨i,(abs_eq hk.le).mpr ?_⟩
    unfold roundRow
    rcases hi with h|h
    · left
      rw [h,Int.mul_ediv_cancel _ hd.ne']
    · right
      rw [h,mul_neg,← neg_mul,Int.mul_ediv_cancel _ hd.ne']
  · refine ⟨((scale m N : ℤ) : ℝ) / ((maxAbs u : ℤ) : ℝ), ?_, fun i => ?_⟩
    · exact div_pos (by exact_mod_cast hk) (by exact_mod_cast hd)
    exact floor_error _ _ _ hd

theorem budget_bound (hm : 0 < m) (hN : 0 < N) (ht : t ≤ N^2) (h : budget N t y) :
    ∀ i, |castRow y i| ≤ (cap m N : ℝ) := by
  intro i
  have sm : 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  apply le_of_sq_le_sq _ (by unfold cap scale; positivity)
  rw [sq_abs]
  calc
    _ ≤ castRow y ⬝ᵥ castRow y := by
      rw [pow_two]
      exact single_le_sum (f := fun i => castRow y i * castRow y i)
        (fun i _ => mul_self_nonneg _) (mem_univ i)
    _ ≤ (t : ℝ) * (2 * m * (scale m N : ℝ)^2) := h
    _ ≤ (N : ℝ)^2 * (2 * m * (scale m N : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    _ ≤ (N : ℝ)^2 * (2 * m * (scale m N : ℝ)^2) * (2*m) :=
      le_mul_of_one_le_right (by positivity) sm
    _ = (cap m N : ℝ)^2 := by
      unfold cap
      push_cast
      ring

private theorem score_bound (hy : ∀ i, |castRow y i| ≤ (cap m N : ℝ))
    (r : Rounded N u v) (bad : y ⬝ᵥ u ≤ 0) :
    castRow y ⬝ᵥ castRow v ≤ (m : ℝ) * cap m N := by
  obtain ⟨c,hc,approx⟩ := r.approx
  have hbad : castRow y ⬝ᵥ castRow u ≤ 0 := by
    have eq : ((y ⬝ᵥ u : ℤ) : ℝ) = castRow y ⬝ᵥ castRow u := by
      simp [castRow,dotProduct]
    rw [← eq, Int.cast_nonpos]
    exact bad
  have err (i) : castRow y i * (castRow v i - c * castRow u i) ≤ (cap m N : ℝ) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (approx i)).trans (hy i)
  calc
    _ ≤ castRow y ⬝ᵥ castRow v - c * (castRow y ⬝ᵥ castRow u) :=
      by linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hbad]
    _ = ∑ i, castRow y i * (castRow v i - c * castRow u i) := by
      rw [dotProduct,dotProduct,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ _ : Fin m, (cap m N : ℝ) := sum_le_sum fun i _ => err i
    _ = _ := by simp

theorem budget_step (hm : 0 < m) (hN : 0 < N) (ht : t ≤ N^2) (h : budget N t y)
    (r : Rounded N u v) (bad : y ⬝ᵥ u ≤ 0) : budget N (t+1) (y+v) := by
  have cross := score_bound (budget_bound hm hN ht h) r bad
  have vc : castRow v ⬝ᵥ castRow v ≤ (m : ℝ) * (scale m N : ℝ)^2 := by
    calc
      _ ≤ ∑ _ : Fin m, (scale m N : ℝ)^2 := by
        apply sum_le_sum
        intro i _
        have hv : |castRow v i| ≤ (scale m N : ℝ) := by
          unfold castRow
          exact_mod_cast r.bound i
        rw [← pow_two]
        exact sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
      _ = _ := by simp
  have hk : 2 * (cap m N : ℝ) ≤ (scale m N : ℝ)^2 := by
    unfold cap scale
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) * N)]
  have he := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) m)
  have heq : castRow (y+v) = castRow y + castRow v := by
    ext i
    simp [castRow]
  unfold budget at h ⊢
  rw [heq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (castRow v) (castRow y)]
  push_cast
  linarith

end RationalLP.Strict
