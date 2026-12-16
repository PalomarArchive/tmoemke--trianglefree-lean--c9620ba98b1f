-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReferenceCase

@[expose] public section

/-! The price of a change at a single book. A hybrid word may fill a
triangle, so the bit incurs the charge for every complete leaf. If the
bit overloads a hub the credit is zero and we move one lone spoke. -/

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m}

noncomputable def credit (P : Model G β) (T : Finset (Fin n)) (a b : Fin n)
    (e : Fin m) (X : Word m) : ℚ :=
  let U := P.fan T X e (G.edge e).1
  let V := P.fan T X e (G.edge e).2
  let C := (P.routed T X e).card
  let p := decide (Odd ((X e).toNat + C))
  if U.card + p.toNat ≤ 2 ∧ V.card + p.toNat ≤ 2 then
    P.budget a b e / 2 * ((C : ℚ) - bit (X e) + bit p) -
      bit p * (∑ K ∈ U ∩ V, P.pagePrice a b K)
  else 0

theorem HubPlan.block_gain (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
    (hu : (P.fan T X e (G.edge e).1).card + (X e).toNat ≤ 2)
    (hv : (P.fan T X e (G.edge e).2).card + (X e).toNat ≤ 2)
    (thin : 0 < (P.routed T X e).card →
      (P.fan T X e (G.edge e).1).card ≤ 1 ∨ (P.fan T X e (G.edge e).2).card ≤ 1) :
    ∃ t A B, P.BookFits T X e t A B ∧
      P.credit T a b e X ≤ P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
      P.bookValue T own a b e t A B - P.oldSpokes T own X e := by
  let i := (G.edge e).1
  let j := (G.edge e).2
  let U := P.fan T X e i
  let V := P.fan T X e j
  let C := (P.routed T X e).card
  let p := decide (Odd ((X e).toNat + C))
  have hp : p.toNat = ((X e).toNat + C) % 2 := by
    by_cases h : Odd ((X e).toNat + C)
    · simp [p,h,Nat.odd_iff.mp h]
    · have h0 := mt Nat.odd_iff.mpr h
      simp only [p,h,decide_false,Bool.toNat_false]
      omega
  change U.card + (X e).toNat ≤ 2 at hu
  change V.card + (X e).toNat ≤ 2 at hv
  change 0 < C → U.card ≤ 1 ∨ V.card ≤ 1 at thin
  dsimp only [credit]
  by_cases fit : U.card + p.toNat ≤ 2 ∧ V.card + p.toNat ≤ 2
  · rw [ite_eq_left fit]
    refine ⟨p,U,V,⟨rfl,rfl,fit.1,fit.2,?_,?_⟩,?_⟩
    · change Even (U.card + p.toNat + (U.card + (X e).toNat + C))
      rw [Nat.even_iff]
      omega
    · change Even (V.card + p.toNat + (V.card + (X e).toNat + C))
      rw [Nat.even_iff]
      omega
    have le := ordinary_pay U V (P.quoteAt T own e i) (P.quoteAt T own e j)
      (P.extraAt T own a b e i j) (P.extraAt T own a b e j i)
      (fun K _ => ⟨P.extraAt_nonneg _ _ _ _ _ _ _ _,P.extraAt_nonneg _ _ _ _ _ _ _ _⟩)
    rw [bookValue,bookPay,oldSpokes]
    linarith only [le]
  rw [ite_eq_right fit]
  have off : X e = false := by
    by_contra ht
    have one : (X e).toNat = 1 := by simp [Bool.eq_true_of_not_eq_false ht]
    omega
  rw [off,Bool.toNat_false] at hp hu hv
  have pos : 0 < C := by omega
  have over : U.card = 2 ∧ V.card ≤ 1 ∨ V.card = 2 ∧ U.card ≤ 1 := by
    have := thin pos
    omega
  obtain ⟨A,B,un,inter,cu,cv,pu,pv,le⟩ := repair U V (P.quoteAt T own e i)
    (P.quoteAt T own e j) (P.extraAt T own a b e i j) (P.extraAt T own a b e j i)
    (P.budget a b e) (by omega) (by omega) over (by
      intro K hk
      obtain ⟨mem,w,out,f,g,H⟩ := fan_frame (G.links_edge e) hk
      exact ⟨P.extraAt_nonneg _ _ _ _ _ _ _ _,P.extraAt_nonneg _ _ _ _ _ _ _ _,
        R.move_price l ev he H mem out,R.move_price l ev he H.flip mem out⟩)
  refine ⟨false,A,B,⟨un,inter,by simpa using cu,by simpa using cv,?_,?_⟩,?_⟩
  · change Even (A.card + false.toNat + (U.card + (X e).toNat + C))
    rw [Nat.even_iff] at pu ⊢
    rw [off,Bool.toNat_false]
    omega
  · change Even (B.card + false.toNat + (V.card + (X e).toNat + C))
    rw [Nat.even_iff] at pv ⊢
    rw [off,Bool.toNat_false]
    omega
  · have one : (1 : ℚ) ≤ (P.routed T X e).card := by exact_mod_cast pos
    simp only [off,bookValue,bookPay,oldSpokes,bit,Bool.false_eq_true,↓reduceIte,
      zero_mul,add_zero,sub_zero]
    linarith only [le,mul_le_mul_of_nonneg_right one (R.budget_pos l he).le]

end TriangleFree.Forest.Model
