-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeCut

@[expose] public section

/-! At a degree-two gate both the signed incidences and the bit
differences balance. Dotting the two-dimensional balance with any
nonzero incidence gives a partner opposite in both coordinates. -/
namespace TriangleFree.Dual.SignedBits
variable {m : ℕ} {a b : Vec m} {X Y : Word m} {i j : Fin m}
    {ok : Fin m → Prop}

theorem opposite_sign {x y : ℚ} (h : x*y < 0)
    (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    y = -x := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all <;> linarith

theorem Match.partner (h : Match X Y b) (total : ∑ i, b i = 0)
    (degree : ∑ i, diff X Y i = 0) (nz : b i ≠ 0) :
    ∃ j, i ≠ j ∧ b j = -b i ∧ diff X Y j = -diff X Y i := by
  let f (j : Fin m) := b i * b j + diff X Y i * diff X Y j
  have zero : ∑ j, f j = 0 := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, total, degree, mul_zero, add_zero]
  have pos : 0 < f i :=
    add_pos_of_pos_of_nonneg (mul_self_pos.mpr nz) (mul_self_nonneg _)
  have ex : ∃ j, f j < 0 := by
    by_contra! no
    have le := Finset.single_le_sum (f := f) (fun j _ => no j) (Finset.mem_univ i)
    exact pos.not_ge (le.trans zero.le)
  obtain ⟨j,neg⟩ := ex
  have ne : i ≠ j := by rintro rfl; exact neg.not_ge pos.le
  have eq : |b i * b j| = |diff X Y i * diff X Y j| := by
    rw [abs_mul, abs_mul, h i, h j]
  have same : b i * b j = diff X Y i * diff X Y j := by
    rcases abs_eq_abs.mp eq with same | anti
    · exact same
    · unfold f at neg
      linarith
  unfold f at neg
  exact ⟨j,ne,opposite_sign (by linarith) (h.cases i) (h.cases j),
    opposite_sign (by linarith) (diff_cases X Y i) (diff_cases X Y j)⟩

def takeTwo (a : Vec m) (i j : Fin m) : Vec m := fun k =>
  if k = i ∨ k = j then a k else 0

theorem sum_takeTwo (a : Vec m) (ne : i ≠ j) : ∑ k, takeTwo a i j k = a i + a j := by
  have eq (k : Fin m) : takeTwo a i j k =
      (if k = i then a i else 0) + (if k = j then a j else 0) := by
    by_cases h : k = i
    · subst k; simp [takeTwo, ne]
    by_cases g : k = j
    · subst k; simp [takeTwo, h]
    simp [takeTwo, h, g]
  simp [eq, Finset.sum_add_distrib]

theorem variation_takeTwo (a : Vec m) (ne : i ≠ j) :
    ∑ k, |takeTwo a i j k| = |a i| + |a j| := by
  rw [← sum_takeTwo (fun k => |a k|) ne]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold takeTwo
  split <;> simp

theorem variation_sub (a : Vec m) (i j : Fin m) :
    ∑ k, |a k - takeTwo a i j k| = (∑ k, |a k|) - ∑ k, |takeTwo a i j k| := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold takeTwo
  split <;> simp

theorem change_pair (di : X i ≠ Y i) (dj : X j ≠ Y j) (k : Fin m) :
    diff X (flip X i j) k = takeTwo (diff X Y) i j k ∧
    diff X (flip Y i j) k = diff X Y k - takeTwo (diff X Y) i j k := by
  by_cases ch : k = i ∨ k = j
  · have ne : X k ≠ Y k := by rcases ch with rfl | rfl <;> assumption
    simp only [diff, flip, takeTwo, ite_eq_left ch]
    cases g : X k <;> cases j' : Y k <;> simp_all
  · simp [takeTwo, flip, ch, diff]

theorem pair_bits (hx : TwoBits ok X) (hy : TwoBits ok Y)
    (di : X i ≠ Y i) (dj : X j ≠ Y j) (ne : i ≠ j) (op : diff X Y j = -diff X Y i) :
    TwoBits ok (flip X i j) := by
  constructor
  · intro k hk
    by_cases ch : k = i ∨ k = j
    · have h : X k ≠ Y k := by rcases ch with rfl | rfl <;> assumption
      apply hy.1 k
      simp only [flip, ite_eq_left ch] at hk
      cases g : X k <;> cases j' : Y k <;> simp_all
    · exact hx.1 k (by simpa only [flip, ite_eq_right ch] using hk)
  · have zero : ∑ k, diff X (flip X i j) k = 0 := by
      simp only [fun k => (change_pair di dj k).1, sum_takeTwo _ ne, op, add_neg_cancel]
    simp only [diff, Finset.sum_sub_distrib, hx.2, sub_eq_zero] at zero
    exact zero

end TriangleFree.Dual.SignedBits
