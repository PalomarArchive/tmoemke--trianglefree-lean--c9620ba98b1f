-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBounds
public import StrongFace.FaceProject

/-!
# Restriction to an exposed face

Once the pivot tests pass, every near maximizer of the rounded objective
lies on the exposed face and every other point is strictly worse for the
cut. Repricing preserves all comparisons within that face.
-/

@[expose] public section

namespace StrongFace

variable {m : ℕ}

theorem opt_nonempty {F : Set (Z m)} (hf : F.Finite) (hn : F.Nonempty) (w : R m) :
    (opt F w).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy,hbest⟩ := hf.toFinset.exists_max_image (val w)
    ⟨x, hf.mem_toFinset.mpr hx⟩
  exact ⟨y,hf.mem_toFinset.mp hy,fun z hz => hbest z (hf.mem_toFinset.mpr hz)⟩

private theorem val_diff (w : R m) (x y : Z m) :
    val w (x-y) = val w x - val w y := by
  simp only [val, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem restrict_opt {F : Set (Z m)} {I J : Finset (Fin m)} {M : Mat m}
    {p x : Z m} {w : R m} {B T : ℤ}
    (hs : Binary F) (hx : x ∈ face F p) (hmax : (opt F w).Nonempty)
    (hm : ∀ i j, |M i j| ≤ 1) (hne : M.det ≠ 0)
    (hu : ∀ i, i ∉ I → ∀ j, M i j = if j = i then 1 else 0)
    (hT : 0 ≤ T) (ht : ∀ i ∈ I, |M i ⬝ᵥ p| ≤ T)
    (hb : (m:ℤ)*((m:ℤ)*m.factorial*T) < B) (hbm : (m:ℤ) < B)
    (hp : supp J p) (hw : supp J w)
    (hround : ∀ d : Z m, (∀ i, |d i| ≤ 1) → 0 ≤ val w d → -(m:ℤ) ≤ p ⬝ᵥ d)
    (hclean : ∀ y ∈ F, p ⬝ᵥ (x-y) < B → ∀ j ∈ J, j ∉ I → (y-x) ⬝ᵥ normal M j = 0) :
    opt (face F (cut M I p)) (reprice M I w) = opt F w := by
  let c := cut M I p
  let G := face F c
  let u := reprice M I w
  have far (y) (hy : y ∈ F) (h : B ≤ p ⬝ᵥ (x-y)) : c ⬝ᵥ y < c ⬝ᵥ x := by
    rw [← sub_pos, ← dotProduct_sub]
    exact cut_pos hm hne hT ht (hs x hx.1 y hy) (hb.trans_le h)
  have near (y) (hy : y ∈ F) (h : p ⬝ᵥ (x-y) < B) : c ⬝ᵥ y = c ⬝ᵥ x := by
    rw [← sub_eq_zero, ← dotProduct_sub]
    exact cut_zero hu (hclean y hy h) hp
  have hface (y) (hy : y ∈ F) : y ∈ G ↔ p ⬝ᵥ (x-y) < B := by
    constructor
    · intro h
      exact lt_of_not_ge (fun he => (far y hy he).not_ge (h.2 x hx.1))
    · intro h
      refine ⟨hy, fun z hz => ?_⟩
      rw [near y hy h]
      rcases lt_or_ge (p ⬝ᵥ (x-z)) B with h'|h'
      · exact (near z hz h').le
      · exact (far z hz h').le
  have keep (y) (hy : y ∈ opt F w) : y ∈ G := by
    apply (hface y hy.1).mpr
    have t := hround (y-x) (hs y hy.1 x hx.1)
      (by rw [val_diff, sub_nonneg]; exact hy.2 x hx.1)
    rw [dotProduct_sub] at t ⊢
    omega
  have scale (y) (hy : y ∈ G) :
      val u y - val u x = ((|M.det| : ℤ) : ℝ) * (val w y - val w x) := by
    rw [← val_diff, ← val_diff]
    exact reprice_val hu (hclean y hy.1 ((hface y hy.1).mp hy)) hw
  have compare (y z) (hy : y ∈ G) (hz : z ∈ G) : val u y ≤ val u z ↔ val w y ≤ val w z := by
    have hpos : (0 : ℝ) < ((|M.det| : ℤ) : ℝ) := Int.cast_pos.mpr (abs_pos.mpr hne)
    rw [← sub_le_sub_iff_right (val u x), scale y hy, scale z hz,
      mul_le_mul_iff_right₀ hpos, sub_le_sub_iff_right]
  ext y
  constructor
  · intro h
    obtain ⟨z,hz⟩ := hmax
    have hzy := (compare z y (keep z hz) h.1).mp (h.2 z (keep z hz))
    exact ⟨h.1.1,fun v hv => (hz.2 v hv).trans hzy⟩
  · intro h
    exact ⟨keep y h,fun z hz => (compare z y hz (keep y h)).mpr (h.2 z hz.1)⟩

end StrongFace
