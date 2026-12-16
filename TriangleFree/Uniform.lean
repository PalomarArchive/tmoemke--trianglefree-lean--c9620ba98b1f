-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Counting
public import TriangleFree.Digits

@[expose] public section

/-! A bound independent of the weight encoding. -/
namespace TriangleFree
variable {m : ℕ} {S : Finset (Word m)} {M : Word m} {w : Vec m} {solve : Solver m}

/-- Use the smaller of a cubic bound and a quadratic-logarithmic bound. -/
def blocks (m : ℕ) := min (2 * m) (4 * (m.log2 + 1)) * m
def rounds (m : ℕ) := blocks m * m

theorem rounds_cubic (m : ℕ) : rounds m ≤ 2*m^3 := by
  calc
    _ ≤ 2*m*m*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_left _ _))
    _ = _ := by ring

theorem rounds_log (m : ℕ) : rounds m ≤ 4*m^2*(m.log2+1) := by
  calc
    _ ≤ 4*(m.log2+1)*m*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_right _ _))
    _ = _ := by ring

theorem block_count (hm : 0 < m) : (blocks m + 1)^m < 2 ^ blocks m := by
  let b := m.log2 + 1
  have large : 4*b*m + 1 < 2^(4*b) := by
    have hu : m < 2^b := Nat.lt_log2_self
    have hv : b < 2^b := Nat.lt_two_pow_self
    have he : 4 * (2^b) * (2^b) ≤ 2^(4*b) := by
      rw [show (4 : ℕ) = 2^2 from rfl, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
    have hm' := Nat.mul_le_mul (show b+1 ≤ 2^b from hv) (show m+1 ≤ 2^b from hu)
    nlinarith
  let a := min (2*m) (4*b)
  have small : a * m + 1 < 2^a := by
    rcases le_total (2*m) (4*b) with le | le
    · unfold a
      rw [min_eq_left le, pow_mul, mul_assoc, ← sq]
      exact pow_four m hm
    · unfold a
      rw [min_eq_right le]
      exact large
  change (a*m+1)^m < 2^(a*m)
  rw [pow_mul]
  exact Nat.pow_lt_pow_left small hm.ne'

theorem run_uniform (ok : Valid S w solve) (start : M ∈ S) :
    Best S w (run solve M (rounds m)) := by
  obtain ⟨X, hx, hbest⟩ := S.exists_max_image (value w) ⟨M, start⟩
  have opt : Best S w X := ⟨hx, hbest⟩
  by_cases hm : m = 0
  · have eq : X = run solve M (rounds m) :=
      (dist_zero_iff _ _).mp (Nat.eq_zero_of_le_zero ((dist_le_dim _ _).trans hm.le))
    rwa [← eq]
  let k := blocks m
  let Y := fun i : ℕ => run solve M (i*m)
  let g := fun i => gap w X (Y i)
  have hk : k * m = rounds m := rfl
  have half : ∀ i, 2 * g (i+1) ≤ g i := by
    intro i
    unfold g Y
    rw [Nat.succ_mul]
    exact run_gap_halves ok start opt (i*m)
  refine ⟨(run_spec ok start _).1, fun Z hZ => (hbest Z hZ).trans ?_⟩
  by_contra! better
  have positive : ∀ i ≤ k, 0 < g i := by
    have mono : Antitone (fun t => gap w X (run solve M t)) :=
      antitone_nat_of_succ_le fun t => (run_gap_step ok start opt t).1
    intro i hi
    have last : 0 < gap w X (run solve M (k*m)) := by
      rw [hk]
      exact sub_pos.mpr better
    exact last.trans_le (mono (Nat.mul_le_mul_right m hi))
  have card : 2^k ≤ (k+1)^m := count_halving X Y w (score_unique k g positive half).1
  exact (block_count (Nat.pos_of_ne_zero hm)).not_ge card

end TriangleFree
