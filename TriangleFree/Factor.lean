-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Graph

@[expose] public section

/-! Reduction from signed-weight triangle-free factors to partial matchings. -/
namespace TriangleFree
namespace Graph

variable {n m : ℕ} (G : Graph n m)

/-- The change in the original objective is bounded for any two binary words. -/
theorem value_gap_le (w : Vec m) (M N : Word m) :
    value w M - value w N ≤ ∑ i, |w i| := by
  unfold value
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases M i <;> cases N i <;> simp [bit, le_abs_self, neg_le_abs]

/-- Add a bonus of one more than the weight range for each occupied degree unit. -/
def factorWeights (w : Vec m) : Vec m :=
  fun i => w i + (1 + ∑ j, |w j|) * ∑ v, G.incidence v i

theorem value_factorWeights (w : Vec m) (X : Word m) :
    value (G.factorWeights w) X =
      value w X + (1 + ∑ j, |w j|) * ∑ v, G.degree X v := by
  unfold factorWeights
  generalize (1 + ∑ j, |w j|) = B
  simp only [value, degree, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]

/-- All edge bonuses are the same since the graph has no loops. -/
theorem factorWeights_apply (w : Vec m) (i : Fin m) :
    G.factorWeights w i = w i + (1 + ∑ j, |w j|) * 2 := by
  have hn := (G.ordered i).ne
  have hi (v : Fin n) : G.incidence v i =
      (if (G.edge i).1 = v then (1 : ℚ) else 0) +
      (if (G.edge i).2 = v then (1 : ℚ) else 0) := by
    unfold incidence
    by_cases h : (G.edge i).1 = v
    · subst v
      simp [hn.symm]
    · simp [h]
  have eq : ∑ v, G.incidence v i = 2 := by
    norm_num [hi, Finset.sum_add_distrib]
  unfold factorWeights
  rw [eq]

/-- Integrality of each vertex degree. -/
theorem degree_isNat (X : Word m) (v : Fin n) : ∃ k : ℕ, G.degree X v = k := by
  refine ⟨∑ i, if ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ X i = true then 1 else 0, ?_⟩
  unfold degree value
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold incidence bit
  cases X i <;> simp

/-- Any feasible nonfactor is deficient by at least one degree unit. -/
theorem degree_deficit {M N : Word m} (hm : G.Feasible M) (h : ¬ G.Factor M)
    (hn : G.Factor N) :
    (∑ v, G.degree M v) + 1 ≤ ∑ v, G.degree N v := by
  obtain ⟨v, hv⟩ : ∃ v, G.degree M v ≠ 2 := by
    by_contra! h'
    exact h ⟨hm,h'⟩
  have small : G.degree M v + 1 ≤ 2 := by
    have lt := lt_of_le_of_ne (hm.1 v) hv
    obtain ⟨k, hk⟩ := G.degree_isNat M v
    rw [hk] at lt ⊢
    exact_mod_cast Nat.succ_le_of_lt (show k < 2 by exact_mod_cast lt)
  have bound (u : Fin n) (_ : u ∈ Finset.univ) :
      G.degree M u + (if v = u then 1 else 0) ≤ G.degree N u := by
    rw [hn.2]
    by_cases hu : v = u
    · subst u
      simpa using small
    · simpa [hu] using hm.1 u
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using Finset.sum_le_sum bound

theorem factor_beats_nonfactor (w : Vec m) {M N : Word m}
    (hm : G.Feasible M) (h : ¬ G.Factor M) (hn : G.Factor N) :
    value (G.factorWeights w) M < value (G.factorWeights w) N := by
  have d := G.degree_deficit hm h hn
  have scaled := mul_le_mul_of_nonneg_left d
    (show (0 : ℚ) ≤ 1 + ∑ j, |w j| by positivity)
  rw [value_factorWeights, value_factorWeights]
  linarith [value_gap_le w M N]

theorem factor_iff_exists_of_best {w : Vec m} {M : Word m}
    (h : Best G.family (G.factorWeights w) M) :
    G.Factor M ↔ ∃ N, G.Factor N := by
  refine ⟨fun hm => ⟨M, hm⟩, ?_⟩
  rintro ⟨N, hn⟩
  by_contra hnf
  exact (G.factor_beats_nonfactor w ((G.mem_family M).mp h.1) hnf hn).not_ge
    (h.2 N ((G.mem_family N).mpr hn.1))

/-- The factor test on the returned word distinguishes the two outcomes. -/
theorem best_factor_or_infeasible {w : Vec m} {M : Word m}
    (h : Best G.family (G.factorWeights w) M) :
    (G.Factor M ∧ ∀ N, G.Factor N → value w N ≤ value w M) ∨ ¬ ∃ N, G.Factor N := by
  by_cases hm : G.Factor M
  · refine Or.inl ⟨hm, fun N hn => ?_⟩
    have hle := h.2 N ((G.mem_family N).mpr hn.1)
    simpa only [value_factorWeights, hn.2, hm.2, add_le_add_iff_right] using hle
  · exact Or.inr (mt (G.factor_iff_exists_of_best h).mpr hm)

end Graph
end TriangleFree
