-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ComparePairs

@[expose] public section

/-! Pairwise transfers preserve the total expected payment. It suffices
to check the payment bound and cancellation on positive local records. -/
namespace TriangleFree.Query.Probe
open Finset

theorem cancel_payments {V A X ι : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
    [Fintype X] [DecidableEq X] [Fintype ι] {d k : ℕ} (L : Law V A k)
    (t : ι → Probe V A X) (ht : ∀ i, (t i).Within d) (budget : 3*d < k)
    (base adj : ι → X → ℚ) (part : ι → ι → X → ℚ)
    (split : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ i x,
      (t i).Reports x z → base i x + ∑ j, part i j x ≤ adj i x)
    (cancel : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ i j x y,
      (t i).Reports x z → (t j).Reports y z → part i j x = -part j i y) :
    (∑ i, (t i).act (base i) L.mass ∅) ≤ ∑ i, (t i).act (adj i) L.mass ∅ := by
  let net := fun i x => ∑ j, part i j x
  have bal := paired_balance L t ht budget net part (fun _ _ _ _ _ _ => rfl) cancel ∅ (by simp)
  rw [← add_zero (∑ i, (t i).act (base i) L.mass ∅),← bal,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [(t i).act_split (base i),(t i).act_split (net i),(t i).act_split (adj i),
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  change (t i).weight L ∅ x * (base i x + net i x) ≤ (t i).weight L ∅ x * adj i x
  rcases ((t i).weight_nonneg L ∅ (ht i) (by simp; omega) x).eq_or_lt with hz|pos
  · rw [← hz,zero_mul,zero_mul]
  obtain ⟨z,_,sz,p,r⟩ := (t i).positive L ∅ (ht i) x pos
  exact mul_le_mul_of_nonneg_left (split z (by simp at sz; omega) p i x r) pos.le

end TriangleFree.Query.Probe
