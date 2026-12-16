-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareTerminal

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X M N : Word m} {x : Word m × β}
    {K : G.Page}

/-- Leaves with both spokes present in the hybrid. -/
noncomputable def fullTips (P : Model G β) (T : Finset (Fin n)) (e : Fin m)
    (X : Word m) :=
  P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2

noncomputable def leafTax (P : Model G β) (T : Finset (Fin n)) (a b : Fin n)
    (e : Fin m) (X : Word m) : ℚ := ∑ K ∈ P.fullTips T e X, P.pagePrice a b K

/-- Enough to pay one budget when the tree edge is absent. If the
chord count is even, neither side needs the additional parity slot. -/
def Backed (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (X : Word m) : Prop :=
  X e = false → (P.routed T X e).Nonempty ∧
    (Odd (P.routed T X e).card → P.Thin T X e)

omit [Fintype β] in
theorem fullTips_at (h : K ∈ P.fullTips T e X) : K ∈ P.T ∧ e ∈ K.val := by
  obtain ⟨mem,_,_,_,_,_,H,_⟩ := mem_fan.mp (mem_inter.mp h).1
  exact ⟨mem,H.mem⟩

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

theorem HubPlan.leaf_tax_nonneg (X : Word m) :
    0 ≤ P.leafTax T a b e X := by
  apply sum_nonneg
  intro K h
  obtain ⟨hk,ek⟩ := fullTips_at h
  exact (R.prices l ev he hk ek).2.1.le

theorem HubPlan.leaf_tax_bound
    (room : (P.fan T X e (G.edge e).1).card ≤ 1) :
    P.leafTax T a b e X ≤ P.budget a b e := by
  have sm : (P.fullTips T e X).card ≤ 1 := (card_le_card inter_subset_left).trans room
  have bd := R.page_sum l ev he (P.fullTips T e X) (fun _ hk => fullTips_at hk)
  rcases Nat.eq_zero_or_pos (P.fullTips T e X).card with z|pos
  · rw [leafTax,card_eq_zero.mp z,sum_empty]
    exact (R.budget_pos l he).le
  norm_num [show (P.fullTips T e X).card = 1 by omega] at bd
  exact bd

/-- A negative value can occur only for a present tree edge with
no selected chord and a completed leaf. This uses the real book
formula even when a parity slot is overloaded. -/
theorem HubPlan.credit_nonneg
    (protect : X e = true → (P.routed T X e).Nonempty ∨ P.fullTips T e X = ∅) :
    0 ≤ P.credit T a b e X := by
  have q := (R.budget_pos l he).le
  let C := (P.routed T X e).card
  let p := decide (Odd ((X e).toNat + C))
  have par : p.toNat = ((X e).toNat + C) % 2 := by
    by_cases h : Odd ((X e).toNat + C)
    · simp [p,h,Nat.odd_iff.mp h]
    simp only [p,h,decide_false,Bool.toNat_false]
    have := mt Nat.odd_iff.mpr h
    omega
  change 0 ≤ if (P.fan T X e (G.edge e).1).card + p.toNat ≤ 2 ∧
    (P.fan T X e (G.edge e).2).card + p.toNat ≤ 2 then
      P.budget a b e / 2 * ((C : ℚ) - bit (X e) + bit p) -
        bit p * P.leafTax T a b e X else 0
  split
  next room =>
    cases hp : p with
    | false =>
      rw [hp,Bool.toNat_false] at par
      have pos : 0 ≤ (C : ℚ) - bit (X e) := by
        cases ht : X e with
        | false => simp [bit]
        | true =>
          rw [ht,Bool.toNat_true] at par
          simp only [bit,↓reduceIte]
          exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ C by omega))
      simp only [bit,Bool.false_eq_true,↓reduceIte,add_zero,zero_mul,sub_zero]
      exact mul_nonneg (half_pos (R.budget_pos l he)).le pos
    | true =>
      rw [hp,Bool.toNat_true] at par room
      have bound := R.leaf_tax_bound l ev he (X := X) (by omega)
      by_cases zero : X e = true ∧ C = 0
      · have nil := (protect zero.1).resolve_left (fun h => by
          have : 0 < C := card_pos.mpr h
          omega)
        simp [leafTax,nil,zero.1,zero.2,bit]
      have big : (2 : ℚ) ≤ (C : ℚ) - bit (X e) + bit true := by
        cases ht : X e <;> rw [ht] at par zero <;>
          simp only [bit,Bool.false_eq_true,↓reduceIte,Bool.toNat_true,Bool.toNat_false] at *
        · have : (1 : ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
          linarith
        have nz : C ≠ 0 := fun h => zero ⟨trivial,h⟩
        have : (2 : ℚ) ≤ C := by exact_mod_cast (show 2 ≤ C by omega)
        linarith
      have le := mul_le_mul_of_nonneg_left big q
      rw [show bit true = 1 by rfl] at le ⊢
      linarith only [le,bound]
  exact le_rfl

end TriangleFree.Forest.Model
