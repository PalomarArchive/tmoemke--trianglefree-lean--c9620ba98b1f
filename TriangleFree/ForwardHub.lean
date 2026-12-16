-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardBalance
public import TriangleFree.ForwardSplit

@[expose] public section

/-! The occupied capacity of a hub is its original degree on the
removed edges. Neither routing nor repairs change the required parity
of this many slots, even when several books share that hub. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d : Fin m}

noncomputable def occupied (P : Model G β) (T : Finset (Fin n)) (X : Word m) (i : Fin n) : ℕ :=
  ∑ e ∈ (P.removed T).filter (fun e => X e = true), countAt G i e

theorem countAt_cast (G : Graph n m) (i : Fin n) (e : Fin m) :
    (countAt G i e : ℚ) = G.incidence i e := by
  simp [countAt,incidence,apply_ite Nat.cast]

theorem occupied_cast (P : Model G β) (T : Finset (Fin n)) (X : Word m) (i : Fin n) :
    (P.occupied T X i : ℚ) = ∑ e ∈ P.removed T, G.incidence i e * bit (X e) := by
  rw [occupied,sum_filter,Nat.cast_sum]
  exact sum_congr rfl fun e _ => by cases X e <;> simp [bit,countAt_cast]

theorem occupied_cap (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (cap : ∀ i, G.degree X i ≤ 2) (i : Fin n) : P.occupied T X i ≤ 2 := by
  have bound : (P.occupied T X i : ℚ) ≤ G.degree X i := by
    rw [occupied_cast,degree,value]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro e _ _
    rw [← countAt_cast]
    cases X e <;> simp [bit]
  exact_mod_cast bound.trans (cap i)

omit [Fintype β] in
theorem fan_count (P : Model G β) (X : Word m) (hi : i ∈ T) (e : Fin m) (u : Fin n) :
    (∑ K ∈ P.fan T X e u, countAt G i (spokeId e u K)) =
      if u = i then (P.fan T X e u).card else 0 := by
  have eq (K) (hk : K ∈ P.fan T X e u) :
      countAt G i (spokeId e u K) = if u = i then 1 else 0 := by
    obtain ⟨_,w,out,_,_,_,H,_⟩ := mem_fan.mp hk
    have ne : w ≠ i := fun h => out (h.symm ▸ hi)
    rw [H.spoke_id,countAt_link H.H,ite_eq_right ne,zero_add]
  rw [sum_congr rfl eq]
  split <;> simp

theorem HubPlan.hub_count (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) (i : Fin n) (hi : i ∈ T) :
    P.occupied T X i =
      (∑ e ∈ P.treeEdges T, (countAt G i e * (X e).toNat +
        arm G i e (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2))) +
        ∑ K ∈ P.chords T X, countAt G i (P.chordOf T K) := by
  have eq (e : Fin m) (_he : e ∈ P.treeEdges T) :
      (if X e = true then countAt G i e else 0) = countAt G i e * (X e).toNat := by
    cases X e <;> simp
  rw [occupied,R.removed_sum l ev X (countAt G i),sum_filter,sum_congr rfl eq]
  simp only [P.fan_count X hi,arm,sum_add_distrib]
  ac_rfl

theorem HubPlan.hub_even (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) (i : Fin n) (p : Fin m → Bool) (U V : Fin m → Finset G.Page)
    (valid : ∀ e ∈ P.treeEdges T, ValidBook (X e) (P.routed T X e).card
      (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2) (p e) (U e) (V e))
    (hi : i ∈ T) :
    Even ((∑ e ∈ P.treeEdges T, (countAt G i e * (p e).toNat + arm G i e (U e) (V e))) +
      P.occupied T X i) := by
  rw [R.hub_count l ev X i hi]
  exact R.forward_balance l X i p U V valid

end TriangleFree.Forest.Model
