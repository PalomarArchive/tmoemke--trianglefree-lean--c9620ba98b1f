-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceMatrix
public import StrongFace.FacePack

/-! A deterministic scan of both signed perturbations at each remaining index. -/

@[expose] public section

namespace StrongFace

variable {m : ℕ}

def test (p a : Z m) (B : ℤ) (s : Bool) : Z m :=
  fun k => p k + (if s then B else -B) * a k

private theorem abs_signed {B : ℤ} (hb : 0 ≤ B) (s : Bool) :
    |if s then B else -B| = B := by
  cases s <;> simp [abs_of_nonneg hb]

theorem test_bound {p a : Z m} {L D B : ℤ} (s : Bool)
    (hp : Bdd p L) (ha : Bdd a D) (hb : 0 ≤ B) :
    Bdd (test p a B s) (L + B * D) := by
  intro i
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_signed hb]
  exact add_le_add (hp i) (mul_le_mul_of_nonneg_left (ha i) hb)

private theorem test_effect (p a x y : Z m) (B : ℤ) (s : Bool) :
    test p a B s ⬝ᵥ y - test p a B s ⬝ᵥ x =
      (if s then B else -B) * ((y-x) ⬝ᵥ a) - p ⬝ᵥ (x-y) := by
  have he : p ⬝ᵥ (x-y) = -(p ⬝ᵥ (y-x)) := by rw [dotProduct_sub, dotProduct_sub, neg_sub]
  rw [← dotProduct_sub, dotProduct_comm (y-x) a, he, sub_neg_eq_add, add_comm]
  simp only [test, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

def scan (J I : Finset (Fin m)) (M : Mat m) (p x : Z m) (B : ℤ)
    (ans : Fin m → Bool → Z m) : Option (Fin m × Z m) :=
  let slots := (List.finRange m).flatMap (fun j => [(j,false),(j,true)])
  let improving := slots.find? (fun ⟨j,s⟩ =>
    let r := test p (normal M j) B s
    decide (j ∈ J ∧ j ∉ I ∧ r ⬝ᵥ x < r ⬝ᵥ ans j s))
  improving.map (fun ⟨j,s⟩ => (j,ans j s))

def Clean (F : Set (Z m)) (J I : Finset (Fin m)) (M : Mat m) (p x : Z m) (B : ℤ) : Prop :=
  ∀ y ∈ F, p ⬝ᵥ (x-y) < B → ∀ j ∈ J, j ∉ I → (y-x) ⬝ᵥ normal M j = 0

variable {F : Set (Z m)} {J I : Finset (Fin m)} {M : Mat m}
  {p x : Z m} {B : ℤ} {ans : Fin m → Bool → Z m}

theorem scan_none (ha : ∀ j s, ans j s ∈ face F (test p (normal M j) B s))
    (hb : 0 ≤ B) (h : scan J I M p x B ans = none) : Clean F J I M p x B := by
  intro y hy gap j hj hi
  unfold scan at h
  have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h)
  have he (s : Bool) : (if s then B else -B) * ((y-x) ⬝ᵥ normal M j) < B := by
    have hn := no (j,s) (by cases s <;> simp [List.mem_finRange])
    have hle : test p (normal M j) B s ⬝ᵥ y ≤ test p (normal M j) B s ⬝ᵥ x :=
      ((ha j s).2 y hy).trans (le_of_not_gt fun hlt => hn (decide_eq_true ⟨hj,hi,hlt⟩))
    have ht := sub_nonpos.mpr hle
    rw [test_effect] at ht
    exact (sub_nonpos.mp ht).trans_lt gap
  rcases lt_trichotomy ((y-x) ⬝ᵥ normal M j) 0 with hn | hz | hp
  · have hneg : 1 ≤ -((y-x) ⬝ᵥ normal M j) := by omega
    have hlt : B * (-((y-x) ⬝ᵥ normal M j)) < B := by
      simpa only [Bool.false_eq_true, ite_false, neg_mul, mul_neg] using he false
    exact False.elim (hlt.not_ge (le_mul_of_one_le_right hb hneg))
  · exact hz
  · have hpos : 1 ≤ ((y-x) ⬝ᵥ normal M j) := by omega
    exact False.elim ((he true).not_ge (le_mul_of_one_le_right hb hpos))

theorem scan_some {j : Fin m} {y : Z m} (hs : Binary F) (hm : ∀ i j, |M i j| ≤ 1)
    (hx : x ∈ face F p) (ha : ∀ j s, ans j s ∈ face F (test p (normal M j) B s))
    (hb : 0 ≤ B) (h : scan J I M p x B ans = some (j,y)) :
    j ∈ J ∧ j ∉ I ∧ (y-x) ⬝ᵥ normal M j ≠ 0 ∧ (∀ k, |(y-x) k| ≤ 1) ∧
      |(y-x) ⬝ᵥ p| ≤ B * ((m : ℤ) * m.factorial) := by
  unfold scan at h
  obtain ⟨⟨j',s⟩,found,eq⟩ := Option.map_eq_some_iff.mp h
  change (j',ans j' s) = (j,y) at eq
  cases eq
  have hdec := List.find?_some found
  have hj : j ∈ J ∧ j ∉ I ∧
      test p (normal M j) B s ⬝ᵥ x < test p (normal M j) B s ⬝ᵥ ans j s :=
    of_decide_eq_true hdec
  have hy := (ha j s).1
  have hd := hs (ans j s) hy x hx.1
  have hnon : 0 ≤ p ⬝ᵥ (x - ans j s) := by
    rw [dotProduct_sub]
    exact sub_nonneg.mpr (hx.2 _ hy)
  have gain := sub_pos.mpr hj.2.2
  rw [test_effect] at gain
  have hlt := sub_pos.mp gain
  refine ⟨hj.1, hj.2.1, ?_, hd, ?_⟩
  · intro hzero
    rw [hzero, mul_zero] at hlt
    exact hlt.not_ge hnon
  · have hval : (ans j s - x) ⬝ᵥ p = -(p ⬝ᵥ (x - ans j s)) := by
      rw [dotProduct_comm, dotProduct_sub, dotProduct_sub, neg_sub]
    rw [hval, abs_neg, abs_of_nonneg hnon]
    apply hlt.le.trans
    apply (le_abs_self _).trans
    rw [abs_mul, abs_signed hb, dotProduct_comm (ans j s - x)]
    exact mul_le_mul_of_nonneg_left (abs_product_bound (normal_bound hm j) hd) hb

end StrongFace
