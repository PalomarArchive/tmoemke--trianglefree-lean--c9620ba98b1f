-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBase

/-!
# Lexicographic objectives on binary families

An integral leading objective changes by at least one whenever it changes
strictly. A scale exceeding the entire possible variation of the second
objective therefore implements both stages in one call.
-/
@[expose] public section
namespace StrongFace

variable {m : ℕ}

theorem abs_product_bound {p d : Z m} {B : ℤ} (hp : Bdd p B) (hd : ∀ i, |d i| ≤ 1) :
    |p ⬝ᵥ d| ≤ (m : ℤ)*B := by
  calc
    |p ⬝ᵥ d| ≤ ∑ i, |p i * d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hd i)).trans (hp i)
    _ = _ := by simp

def pack (B : ℤ) (b r : Z m) : Z m := fun i => ((m : ℤ)*B+1)*b i+r i

theorem pack_bound {B A : ℤ} {b r : Z m} (hB : 0 ≤ B) (hb : Bdd b A) (hr : Bdd r B) :
    Bdd (pack B b r) (((m : ℤ)*B+1)*A + B) := by
  intro i
  have hn : 0 ≤ (m : ℤ)*B+1 := by positivity
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg hn]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb i) hn) (hr i)

/-- Each packed objective increases the exponent of the common size bound
by one. This includes the case of zero edges. -/
theorem pack_pow_bound {B : ℤ} {b r : Z m} {k : ℕ}
    (hB : 0 ≤ B) (hb : Bdd b ((((m : ℤ)+1)*B+1)^k)) (hr : Bdd r B) :
    Bdd (pack B b r) ((((m : ℤ)+1)*B+1)^(k+1)) := by
  let L : ℤ := ((m : ℤ)+1)*B+1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have he : 1 ≤ L^k := one_le_pow₀ hL
  intro i
  calc
    _ ≤ ((m : ℤ)*B+1)*L^k + B := pack_bound hB hb hr i
    _ ≤ ((m : ℤ)*B+1)*L^k + B*L^k :=
      add_le_add_right (le_mul_of_one_le_right hB he) _
    _ = L ^ (k+1) := by rw [pow_succ]; unfold L; ring

theorem pack_dot (B : ℤ) (b r x : Z m) :
    pack B b r ⬝ᵥ x = ((m : ℤ)*B+1)*(b ⬝ᵥ x) + r ⬝ᵥ x := by
  simp only [pack, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem pack_lt {B : ℤ} {b r x y : Z m} (hB : 0 ≤ B) (hr : Bdd r B)
    (hd : ∀ i, |(x-y) i| ≤ 1) (hlt : b ⬝ᵥ x < b ⬝ᵥ y) :
    pack B b r ⬝ᵥ x < pack B b r ⬝ᵥ y := by
  have h := (abs_le.mp (abs_product_bound hr hd)).2
  rw [dotProduct_sub] at h
  have hstep : b ⬝ᵥ x + 1 ≤ b ⬝ᵥ y := by omega
  have hscale := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (m : ℤ) * B + 1 by positivity)
  rw [pack_dot, pack_dot]
  linarith

theorem pack_face {S : Set (Z m)} {B : ℤ} {b r : Z m}
    (hs : Binary S) (hn : (face S b).Nonempty) (hB : 0 ≤ B) (hr : Bdd r B) :
    face S (pack B b r) = face (face S b) r := by
  ext x
  constructor
  · rintro ⟨hx,hmax⟩
    have hlead : x ∈ face S b := by
      refine ⟨hx,fun y hy => le_of_not_gt fun h => ?_⟩
      obtain ⟨z,hz⟩ := hn
      exact (hmax z hz.1).not_gt (pack_lt hB hr (hs x hx z hz.1) (h.trans_le (hz.2 y hy)))
    refine ⟨hlead,?_⟩
    intro y hy
    have heq := le_antisymm (hlead.2 y hy.1) (hy.2 x hx)
    have h := hmax y hy.1
    rw [pack_dot, pack_dot, heq] at h
    exact le_of_add_le_add_left h
  · rintro ⟨hx,hmax⟩
    refine ⟨hx.1,?_⟩
    intro y hy
    rcases (hx.2 y hy).lt_or_eq with h | h
    · exact (pack_lt hB hr (hs y hy x hx.1) h).le
    · have hlead : y ∈ face S b := ⟨hy, fun z hz => (hx.2 z hz).trans_eq h.symm⟩
      rw [pack_dot, pack_dot, h]
      exact add_le_add_right (hmax y hlead) _

end StrongFace
