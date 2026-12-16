-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FirstCut

@[expose] public section

/-! Initial genericity for integer variations at a cycle. On the cycle
we use the changes relative to the current assignment. The reference
signs convert them into changes of the original bits. -/
namespace TriangleFree.Search.FirstCut
open TriangleFree.Dual TriangleFree.Restore TriangleFree.ParitySystem
open scoped Classical
noncomputable section

variable {n m k : ℕ} {W : Wires n m} (C : CycleOdd.Trace W.rev k)
  (A : Assignment n m)

/-- The only disagreement occurs on the closing wire. -/
def LastDisagreement : Prop :=
  ∀ i, A (C.right i).1 (C.right i).2 ≠ A (W.rev (C.right i)).1 (W.rev (C.right i)).2 ↔
    i.val + 1 = k

private theorem price_difference (F : Table n m ℚ) (d : Port n m → ℝ)
    (X Y : Word (n*m)) :
    weight (perturb F d) X - weight (perturb F d) Y =
      ((weight F X - weight F Y : ℚ) : ℝ) +
        price d (fun p => delta X Y (finProdFinEquiv p)) := by
  have hw (Z : Word (n*m)) : weight (perturb F d) Z =
      ((weight F Z : ℚ) : ℝ) + ∑ p, d p * indicator (Z (finProdFinEquiv p)) := by
    simp only [weight, perturb, ParitySystem.read, priceScore, Fintype.sum_prod_type,
      Finset.sum_add_distrib, Rat.cast_sum]
  rw [hw X, hw Y, Rat.cast_sub, add_sub_add_comm, ← Finset.sum_sub_distrib, price]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp [delta, indicator, apply_ite Int.cast, mul_sub, mul_comm]

private theorem wire_agreement (last : LastDisagreement C A)
    {L R : Flow k} {a : ℤ} (bal : Balanced L R a) (i : Fin k) :
    portSign A (C.right i) * R i =
      portSign A (C.left (CycleOdd.next i)) * L (CycleOdd.next i) := by
  have h := last i
  rw [C.wire] at h
  obtain ⟨u, h0, hk, hu⟩ := bal
  rw [(hu i).2, (hu _).1]
  by_cases e : i.val + 1 = k
  · have ne := h.mpr e
    have right : portSign A (C.right i) = -portSign A (C.left (CycleOdd.next i)) := by
      unfold portSign dir
      cases hr : A (C.right i).1 (C.right i).2 <;>
        cases hl : A (C.left (CycleOdd.next i)).1 (C.left (CycleOdd.next i)).2 <;>
        simp_all
    rw [right, show (CycleOdd.next i).val = 0 by simp [CycleOdd.next, e], e, hk, h0, neg_mul_neg]
  · have eq := not_not.mp (mt h.mp e)
    have step : (CycleOdd.next i).val = i.val + 1 := by
      simp [CycleOdd.next, show i.val + 1 < k by omega]
    rw [step]
    simp only [portSign, dir, eq]

private def Records (U : Flow (n*m)) (L R : Flow k) (z : Port n m → ℤ) : Prop :=
  (∀ p : Port n m, U (finProdFinEquiv p) = if used C p then 0 else z p) ∧
  (∀ i, z (C.left i) = portSign A (C.left i) * L i) ∧
  ∀ i, z (C.right i) = portSign A (C.right i) * R i

private theorem relative_change (X Y : Word (n*m)) (p : Port n m) :
    delta X Y (finProdFinEquiv p) = portSign A p *
      ((if relative A X p then (1 : ℤ) else 0) - (if relative A Y p then 1 else 0)) := by
  unfold delta relative portSign dir
  cases X (finProdFinEquiv p) <;> cases Y (finProdFinEquiv p) <;> cases A p.1 p.2 <;> decide

private theorem pair_records (S : Domain n m) (G : Table n m ℝ) (X Y : Word (n*m)) :
    Records C A ((step C S G A).outside X Y) ((step C S G A).left X Y)
      ((step C S G A).right X Y) (fun p => delta X Y (finProdFinEquiv p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    by_cases h : used C p <;> simp [Contraction.outside, step, cut, delta, exterior, h]
  · intro i
    simpa [Contraction.left, step, cut, delta] using relative_change A X Y (C.left i)
  · intro i
    simpa [Contraction.right, step, cut, delta] using relative_change A X Y (C.right i)

private theorem pre_price {S : Domain n m} {F : Table n m ℚ} {d : Port n m → ℝ}
    {U : Flow (n*m)} {L R : Flow k} {v : ℝ}
    (h : (step C S (perturb F d) A).Pre U L R v) :
    ∃ (z : Port n m → ℤ) (q : ℚ), Records C A U L R z ∧ v = (q : ℝ) + price d z := by
  induction h with
  | zero => exact ⟨0, 0, by simp [Records], by simp [price]⟩
  | pair X Y _ _ =>
    exact ⟨_, _, pair_records C A _ _ X Y, price_difference F d X Y⟩
  | add _ _ h h' =>
    obtain ⟨z, q, ⟨hz, hl, hr⟩, eq⟩ := h
    obtain ⟨z', q', ⟨hz', hl', hr'⟩, eq'⟩ := h'
    refine ⟨z + z', q + q', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p
      by_cases h : used C p <;> simp [hz, hz', h]
    · intro i
      simp only [Pi.add_apply, hl, hl', mul_add]
    · intro i
      simp only [Pi.add_apply, hr, hr', mul_add]
    · simp only [eq, eq', price, Pi.add_apply, Int.cast_add, Rat.cast_add, add_mul,
        Finset.sum_add_distrib, add_add_add_comm]
  | scale c _ h =>
    obtain ⟨z, q, ⟨hz, hl, hr⟩, eq⟩ := h
    refine ⟨c • z, c * q, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p
      by_cases h : used C p <;> simp [hz, h]
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, hl, mul_left_comm c]
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, hr, mul_left_comm c]
    · simp [eq, price, Finset.mul_sum, mul_assoc]

private theorem balance_physical (last : LastDisagreement C A)
    {U : Flow (n*m)} {L R : Flow k} {a : ℤ} {z : Port n m → ℤ}
    (records : Records C A U L R z)
    (closed : ∀ p : Port n m, U (finProdFinEquiv p) = U (finProdFinEquiv (W.rev p)))
    (bal : Balanced L R a) : ∀ p, z p = z (W.rev p) := by
  obtain ⟨hu, hl, hr⟩ := records
  have cycle (i : Fin k) : z (C.right i) = z (W.rev (C.right i)) := by
    rw [C.wire, hr, hl, wire_agreement C A last bal]
  have at_used (p : Port n m) (h : used C p) : z p = z (W.rev p) := by
    rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨j,rfl⟩ := CycleOdd.next_surjective k i
      rw [← C.wire, W.inv]
      exact (cycle j).symm
    · exact cycle i
  intro p
  by_cases h : used C p
  · exact at_used p h
  by_cases hm : used C (W.rev p)
  · have eq := (at_used _ hm).symm
    rwa [W.inv p] at eq
  simpa only [hu, h, hm, ite_false] using closed p

variable (S : Domain n m) (F : Table n m ℚ) {d π : Port n m → ℝ}

/-- At the first cut every physical change of a balanced zero-price
variation vanishes. The opposite adjustments cancel on the original
wires before independence is applied. -/
theorem pre_zero (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (last : LastDisagreement C A) {U : Flow (n*m)} {L R : Flow k} {a : ℤ}
    (pre : (step C S (perturb F (d+π)) A).Pre U L R 0)
    (closed : (step C S (perturb F (d+π)) A).closed U)
    (bal : Balanced L R a) : U = 0 ∧ L = 0 ∧ R = 0 ∧ a = 0 := by
  obtain ⟨z, q, recs, eq⟩ := pre_price C A pre
  have phys := balance_physical C A last recs closed bal
  rw [balanced_price W.inv d π anti z phys] at eq
  have vanish := ind q (fun p => (z p : ℚ)) (by simpa only [Rat.cast_intCast,price] using eq.symm)
  have hz (p : Port n m) : z p = 0 := by exact_mod_cast vanish.2 p (Finset.mem_univ _)
  have force (p : Port n m) (x : ℤ) (e : z p = portSign A p * x) : x = 0 := by
    rw [hz] at e
    simpa [← mul_assoc, portSign_unit] using congrArg (portSign A p * ·) e.symm
  obtain ⟨hu, hl, hr⟩ := recs
  have left (i : Fin k) : L i = 0 := force _ _ (hl i)
  refine ⟨?_, funext left, funext (fun i => force _ _ (hr i)), ?_⟩
  · funext i
    obtain ⟨p,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective i
    simp [hu,hz]
  · obtain ⟨u,h0,hk,hu'⟩ := bal
    by_cases empty : k = 0
    · rw [empty, h0] at hk
      omega
    let i : Fin k := ⟨0, by omega⟩
    have e : L i = u 0 := (hu' i).1
    rw [left, h0] at e
    exact e.symm

theorem generic_before (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (last : LastDisagreement C A) :
    (step C S (perturb F (d+π)) A).GenericBefore := by
  intro U L R a pre closed bal
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pre_zero C A S F ind anti last pre closed bal
  simp

theorem cut_generic (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (last : LastDisagreement C A) :
    (cut C S (perturb F (d+π)) A).Generic :=
  (step C S (perturb F (d+π)) A).local_generic (generic_before C A S F ind anti last)

theorem generic_after (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (last : LastDisagreement C A)
    (peak : ∀ v, MaxWord (S v) (perturb F (d+π) v) (A v))
    (links : ∀ i, Link S (perturb F (d+π)) A (C.left i) (C.right i)) :
    (step C S (perturb F (d+π)) A).GenericAfter :=
  (step C S (perturb F (d+π)) A).propagate (certified C S _ A peak links)
    (generic_before C A S F ind anti last)

end
end TriangleFree.Search.FirstCut
