-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualMass

@[expose] public section

/-!
The variation of a priced objective splits into its original gain,
wire drift discrepancies and row gains. The wire coefficients are
formed from unrestricted oriented weights by antisymmetrization.
-/
namespace TriangleFree.Dual

variable {n m : ℕ}

private theorem price_gain (S : Domain n m) (A : Assignment n m) (α : Table n m ℚ)
    (π : Port n m → ℚ) :
    gain S A α (priceScore π) = ∑ p, π p * drift S A α p := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [change,priceScore,drift,← Finset.sum_sub_distrib,← mul_sub,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem gain_components (S : Domain n m) (A : Assignment n m) (F : Table n m ℚ)
    (T : Family n m) (α : Table n m ℚ) (π : Port n m → ℚ) (fee : Row n m → ℚ) :
    gain S A α (priced F T π fee) = gain S A α F + gain S A α (priceScore π) +
      ∑ r ∈ T, fee r * gain S A α (rowScore r) := by
  simp only [gain,change,priced,add_sub_add_comm,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [← Finset.sum_sub_distrib,← mul_sub,Finset.mul_sum]
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem wire_gain (W : Wires n m) (w d : Port n m → ℚ) :
    ∑ p, (w p - w (W.rev p)) * d p = ∑ p, w p * (d p - d (W.rev p)) := by
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  let e : Equiv.Perm (Port n m) := ⟨W.rev,W.rev,W.inv,W.inv⟩
  have eq := Equiv.sum_comp e (fun p => w p * d (W.rev p))
  change (∑ p, w (W.rev p) * d (W.rev (W.rev p))) = ∑ p, w p * d (W.rev p) at eq
  have h (p) : W.rev (W.rev p) = p := W.inv p
  simpa only [h] using eq

theorem gain_priced (W : Wires n m) (S : Domain n m) (A : Assignment n m) (F : Table n m ℚ)
    (T : Family n m) (α : Table n m ℚ) (w : Port n m ⊕ Row n m → ℚ) :
    gain S A α (priced F T (fun p => w (.inl p) - w (.inl (W.rev p))) (fun r => w (.inr r))) =
      gain S A α F + ∑ j : Port n m ⊕ Row n m, w j *
        Sum.elim (fun p => drift S A α p - drift S A α (W.rev p))
          (fun r => if r ∈ T then gain S A α (rowScore r) else 0) j := by
  rw [gain_components,price_gain,wire_gain W (fun p => w (.inl p)),Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,add_assoc]

end TriangleFree.Dual
