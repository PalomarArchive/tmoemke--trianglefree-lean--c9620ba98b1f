-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeBits

@[expose] public section

/-! The sum of signed changes and the parity change have the same
residue modulo two. In particular any absolute sum at most one is
already the indicator that the terminal test has changed. -/
namespace TriangleFree.Dual
namespace SignedBits

variable {m : ℕ} {X Y : Word m} {b : Vec m}

def Match (X Y : Word m) (b : Vec m) : Prop :=
  ∀ i, |b i| = |diff X Y i|

theorem diff_cases (X Y : Word m) (i : Fin m) :
    diff X Y i = 0 ∨ diff X Y i = 1 ∨ diff X Y i = -1 := by
  cases h : X i <;> cases g : Y i <;> simp [diff, bit, h, g]

theorem Match.cases (h : Match X Y b) (i : Fin m) :
    b i = 0 ∨ b i = 1 ∨ b i = -1 := by
  have eq := h i
  rcases diff_cases X Y i with e | e | e <;> rw [e] at eq
  · exact Or.inl (abs_eq_zero.mp (eq.trans (abs_zero)))
  · exact Or.inr (abs_eq_abs.mp eq)
  · rw [abs_neg] at eq
    exact Or.inr (abs_eq_abs.mp eq)

theorem Match.residue (h : Match X Y b) (T : Finset (Fin m)) :
    ∃ z : ℤ, (z : ℚ) = ∑ i ∈ T, b i ∧ (z : ZMod 2) = parity T Y - parity T X := by
  have one (i : Fin m) : ∃ z : ℤ, (z : ℚ) = b i ∧ (z : ZMod 2) =
      (if Y i then 1 else 0) - (if X i then 1 else 0) := by
    have hm := h i
    have neg : (-1 : ZMod 2) = 1 := by decide
    rcases h.cases i with e | e | e
    · refine ⟨0, by simp [e], ?_⟩
      cases g : X i <;> cases j : Y i <;> simp [e, diff, bit, g, j] at hm ⊢
    · refine ⟨1, by simp [e], ?_⟩
      cases g : X i <;> cases j : Y i <;> simp [e, diff, bit, g, j, neg] at hm ⊢
    · refine ⟨-1, by simp [e], ?_⟩
      cases g : X i <;> cases j : Y i <;> simp [e, diff, bit, g, j, neg] at hm ⊢
  choose z hz using one
  refine ⟨∑ i ∈ T, z i, ?_, ?_⟩
  · rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (hz i).1
  · unfold parity
    rw [Int.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (hz i).2

theorem Match.small (h : Match X Y b) (T : Finset (Fin m)) (le : |∑ i ∈ T, b i| ≤ 1) :
    marked T X Y = |∑ i ∈ T, b i| := by
  obtain ⟨z,eq,mod⟩ := h.residue T
  rw [← eq] at le ⊢
  have bound : |z| ≤ 1 := by exact_mod_cast le
  have range := abs_le.mp bound
  have cases : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  unfold marked
  have iff : parity T Y = parity T X ↔ (z : ZMod 2) = 0 := by rw [mod,sub_eq_zero]
  simp only [iff]
  rcases cases with rfl | rfl | rfl <;> norm_num

theorem Match.large (h : Match X Y b) (T : Finset (Fin m)) (gt : 1 < |∑ i ∈ T, b i|) :
    2 ≤ |∑ i ∈ T, b i| := by
  obtain ⟨z,eq,_⟩ := h.residue T
  rw [← eq] at gt ⊢
  have bound : 1 < |z| := by exact_mod_cast gt
  exact_mod_cast (show 2 ≤ |z| by omega)

theorem Match.total (h : Match X Y b) {ok : Fin m → Prop} (hx : TwoBits ok X)
    (hy : TwoBits ok Y) : ∑ i, |b i| ≤ 4 := by
  have le : ∑ i, |b i| ≤ ∑ i, (bit (X i) + bit (Y i)) := by
    apply Finset.sum_le_sum
    intro i _
    rw [h i]
    cases g : X i <;> cases j : Y i <;> norm_num [diff, bit, g, j]
  rw [Finset.sum_add_distrib, hx.2, hy.2] at le
  exact le.trans (by norm_num)

end SignedBits
end TriangleFree.Dual
