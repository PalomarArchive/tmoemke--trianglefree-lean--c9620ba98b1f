-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Gap

@[expose] public section

/-! A bound on the number of distinct subset sums of binary objective gaps. -/
namespace TriangleFree
variable {m k : ℕ}

/-- The sign of a nonzero difference in a given coordinate depends only on X.
It therefore suffices to count the selected words that differ there. -/
def counts (X : Word m) (Y : ℕ → Word m) (f : Fin k → Bool) (e : Fin m) : Fin (k+1) :=
  ⟨(Finset.univ.filter fun i : Fin k => f i = true ∧ X e ≠ Y i.val e).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem gap_sum_counts (X : Word m) (Y : ℕ → Word m) (w : Vec m) (f : Fin k → Bool) :
    (∑ i : Fin k, bit (f i) * gap w X (Y i.val)) =
    ∑ e : Fin m, (if X e then w e else -w e) * (counts X Y f e).val := by
  simp only [gap, value, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold counts
  dsimp only
  rw [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases f i <;> cases X e <;> cases Y i.val e <;> simp [bit]

/-- If all subset sums of k gaps are distinct, there are at most (k+1)^m
of them, irrespective of the numerical size of the weights. -/
theorem count_halving (X : Word m) (Y : ℕ → Word m) (w : Vec m)
    (unique : Function.Injective (fun f : Fin k → Bool =>
      ∑ i : Fin k, bit (f i) * gap w X (Y i.val))) :
    2 ^ k ≤ (k+1) ^ m := by
  have inj : Function.Injective (counts (k := k) X Y) := by
    intro f g h
    apply unique
    dsimp only
    rw [gap_sum_counts, gap_sum_counts, h]
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

end TriangleFree
