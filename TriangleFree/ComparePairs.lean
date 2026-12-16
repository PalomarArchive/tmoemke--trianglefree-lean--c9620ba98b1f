-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareRecords

@[expose] public section

/-! Pairwise cancellation at a gate of unbounded arity. Only the two
procedures associated with each pair must run after the conditioning
record. Constants in the depth bound are independent of that arity. -/
namespace TriangleFree.Query.Probe
open Finset
variable {V A X Y : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {k d : ℕ}

theorem after_record {t : Probe V A X} {u : Probe V A Y}
    (L : Law V A k) {s : Record V A} (small : s.card ≤ d)
    (ht : t.Within d) (hu : u.Within d) (budget : 3*d < k)
    (f : X → ℚ) (g : Y → ℚ)
    (same : ∀ z, z.card ≤ 2*d → 0 < L.mass z →
       ∀ x y, t.Reports x z → u.Reports y z → f x = g y) :
    t.act f L.mass s = u.act g L.mass s := by
  apply t.act_eq_of_reports u L s ht hu (by omega) f g
  intro z hz pos x y tx uy
  obtain ⟨r,_,size,p,rx,ry⟩ := tx.small_pair uy ht hu hz pos
  exact same r (by omega) p x y rx ry

theorem paired_balance {ι : Type} [Fintype ι]
    (L : Law V A k) (t : ι → Probe V A X) (ht : ∀ i, (t i).Within d)
    (budget : 3*d < k) (f : ι → X → ℚ) (part : ι → ι → X → ℚ)
    (split : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ i x,
      (t i).Reports x z → f i x = ∑ j, part i j x)
    (cancel : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ i j x y,
      (t i).Reports x z → (t j).Reports y z → part i j x = -part j i y)
    (s : Record V A) (small : s.card ≤ d) :
    ∑ i, (t i).act (f i) L.mass s = 0 := by
  have eq (i) : (t i).act (f i) L.mass s = ∑ j, (t i).act (part i j) L.mass s := by
    rw [payoff_sum]
    apply after_record L small (ht i) (ht i) budget
    intro z hz pos x y hx hy
    rw [hx.unique hy (by omega) pos]
    exact split z hz pos i y hy
  have rev (i j) : (t i).act (part i j) L.mass s = -(t j).act (part j i) L.mass s := by
    rw [← payoff_neg]
    exact after_record L small (ht i) (ht j) budget _ _ (fun z hz pos => cancel z hz pos i j)
  have both : (∑ i, ∑ j, (t i).act (part i j) L.mass s) =
      -(∑ i, ∑ j, (t i).act (part i j) L.mass s) := by
    calc
      _ = ∑ i, ∑ j, -(t j).act (part j i) L.mass s :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => rev i j
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  rw [sum_congr rfl (fun i _ => eq i)]
  linarith only [both]

end TriangleFree.Query.Probe
