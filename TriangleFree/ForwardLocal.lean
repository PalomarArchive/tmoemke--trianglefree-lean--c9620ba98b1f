-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardRepair

@[expose] public section

/-! A choice for a single book preserves both incident parities and
all tip loads, including when a lone spoke must move. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {α : Type} [DecidableEq α]

def bookPay (p : Bool) (U V : Finset α) (X Y η θ D : α → ℚ) (q : ℚ) : ℚ :=
  spokePay U V X Y η θ + bit p * (q/2 - ∑ K ∈ U ∩ V, D K)

structure ValidBook (h : Bool) (C : ℕ) (U V : Finset α)
    (p : Bool) (U' V' : Finset α) : Prop where
  union : U' ∪ V' = U ∪ V
  inter : U' ∩ V' = U ∩ V
  left : U'.card + p.toNat ≤ 2
  right : V'.card + p.toNat ≤ 2
  parity_left : Even (U'.card + p.toNat + (U.card + h.toNat + C))
  parity_right : Even (V'.card + p.toNat + (V.card + h.toNat + C))

variable {h p : Bool} {C : ℕ} {U V U' V' : Finset α}

theorem ValidBook.left_even (B : ValidBook h C U V p U' V') :
    Even (p.toNat + U'.card + U.card + h.toNat + C) := by
  convert B.parity_left using 1
  ac_rfl

theorem ValidBook.right_even (B : ValidBook h C U V p U' V') :
    Even (p.toNat + V'.card + V.card + h.toNat + C) := by
  convert B.parity_right using 1
  ac_rfl

theorem ValidBook.tip (B : ValidBook h C U V p U' V') (k : α) :
    (if k ∈ U' then (1:ℕ) else 0) + (if k ∈ V' then 1 else 0) =
    (if k ∈ U then 1 else 0) + (if k ∈ V then 1 else 0) := by
  have split (S T : Finset α) :
      (if k ∈ S then (1:ℕ) else 0) + (if k ∈ T then 1 else 0) =
      (if k ∈ S ∪ T then 1 else 0) + (if k ∈ S ∩ T then 1 else 0) := by
    by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp [s,t]
  rw [split U' V',split U V,B.union,B.inter]

variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {d e : Fin m} {own : Fin m → Fin n}

theorem HubPlan.localBound (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (h : Bool) (C : ℕ) (A U V : Finset G.Page)
    (X Y η θ : G.Page → ℚ)
    (disj : Disjoint A (U ∩ V)) (cap : A.card ≤ C)
    (ok : ∀ K ∈ A ∪ (U ∩ V), K ∈ P.T ∧ e ∈ K.val)
    (selected : h = true → A = ∅ ∧ U ∩ V = ∅)
    (hu : U.card + h.toNat ≤ 2) (hv : V.card + h.toNat ≤ 2)
    (thin : 0 < C → U.card ≤ 1 ∨ V.card ≤ 1)
    (clear : U.card = 2 ∨ V.card = 2 → A = ∅)
    (prices : ∀ k ∈ U ∪ V, 0 ≤ η k ∧ 0 ≤ θ k ∧
      X k - (Y k + θ k) ≤ P.budget a b e / 2 ∧
      Y k - (X k + η k) ≤ P.budget a b e / 2) :
    ∃ (p : Bool) (U' V' : Finset G.Page), ValidBook h C U V p U' V' ∧
      (∑ K ∈ A, P.pagePrice a b K) ≤
        P.budget a b e / 2 * ((C : ℚ) - bit h) +
        bookPay p U' V' X Y η θ (P.pagePrice a b) (P.budget a b e) -
        ((∑ k ∈ U, X k) + (∑ k ∈ V, Y k)) := by
  classical
  let p := decide (Odd (h.toNat + C))
  have hp : p.toNat = (h.toNat + C) % 2 := by
    by_cases r : Odd (h.toNat + C)
    · simp [p,r,Nat.odd_iff.mp r]
    · have h0 := mt Nat.odd_iff.mpr r
      simp only [p,r,decide_false,Bool.toNat_false]
      omega
  by_cases fit : U.card + p.toNat ≤ 2 ∧ V.card + p.toNat ≤ 2
  · refine ⟨p,U,V,⟨rfl,rfl,fit.1,fit.2,?_,?_⟩,?_⟩
    · rw [Nat.even_iff]
      omega
    · rw [Nat.even_iff]
      omega
    apply R.book_forward l ev he h C A (U ∩ V) _ _ disj cap ok selected
    left
    constructor
    · exact add_le_add_left (ordinary_pay U V X Y η θ
        (fun k hk => ⟨(prices k hk).1,(prices k hk).2.1⟩)) _
    · intro odd
      have pos : 0 < C := by rw [Nat.odd_iff] at odd; omega
      rcases thin pos with su|sv
      · exact le_trans (card_le_card inter_subset_left) su
      · exact le_trans (card_le_card inter_subset_right) sv
  have hh : h = false := by
    by_contra ht
    have one : h.toNat = 1 := by simp [Bool.eq_true_of_not_eq_false ht]
    omega
  subst h
  simp only [Bool.toNat_false,zero_add,add_zero] at hp hu hv
  have pos : 0 < C := by omega
  have over : U.card = 2 ∧ V.card ≤ 1 ∨ V.card = 2 ∧ U.card ≤ 1 := by
    have := thin pos
    omega
  have empty := clear (by omega)
  obtain ⟨U',V',un,inter,cu,cv,pu,pv,le⟩ :=
    repair U V X Y η θ (P.budget a b e) hu hv over prices
  refine ⟨false,U',V',⟨un,inter,by simpa using cu,by simpa using cv,?_,?_⟩,?_⟩
  · rw [Nat.even_iff] at pu ⊢
    simp only [Bool.toNat_false]
    omega
  · rw [Nat.even_iff] at pv ⊢
    simp only [Bool.toNat_false]
    omega
  · have nn : 0 ≤ P.budget a b e := by
      refine add_nonneg (mem_treeEdges.mp he).1.1.le ?_
      split
      · exact P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
      · exact le_rfl
    have one : (1 : ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
    simp only [empty,sum_empty,bookPay,bit,Bool.false_eq_true,↓reduceIte,
      zero_mul,add_zero,sub_zero]
    linarith only [le,mul_le_mul_of_nonneg_right one nn]

end TriangleFree.Forest.Model
