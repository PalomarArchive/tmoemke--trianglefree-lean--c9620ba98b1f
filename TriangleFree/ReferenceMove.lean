-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookReplacement

@[expose] public section

/-! If all selected spokes lie on one side, their mates lie on the
other side. Move a strictly cheap one and activate the base bit. The
new book has the same tip counts and hub parities and earns more. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {α : Type} [DecidableEq α]

theorem lone_move {k : α} {V : Finset α} (hk : k ∈ V) (size : V.card ≤ 2) :
    ValidBook false 0 ∅ V true {k} (V.erase k) := by
  have count := card_erase_add_one hk
  constructor
  · ext t
    by_cases h : t = k <;> simp [h,hk]
  · ext t
    by_cases h : t = k <;> simp [h]
  · simp
  · simpa only [Bool.toNat_true,count] using size
  · simp
  · simp only [Nat.even_iff,Bool.toNat_false,Bool.toNat_true]
    omega

theorem lone_gain {k : α} {V : Finset α} (hk : k ∈ V)
    (X Y η θ D : α → ℚ) (q : ℚ) (nn : ∀ t, 0 ≤ η t ∧ 0 ≤ θ t)
    (cheap : Y k - X k < q / 2) :
    (∑ t ∈ V, Y t) < bookPay true {k} (V.erase k) X Y η θ D q := by
  have h := ordinary_pay {k} (V.erase k) X Y η θ (fun t _ => nn t)
  have no : {k} ∩ V.erase k = ∅ := by
    ext t
    by_cases eq : t = k <;> simp [eq]
  rw [bookPay,no,sum_empty,sub_zero,show bit true = 1 from rfl,one_mul,
    ← add_sum_erase _ Y hk]
  rw [sum_singleton] at h
  linarith only [h,cheap]

variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {K : G.Page} {X : Word m}

theorem HubPlan.improve_lone (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T) (off : X e = false)
    (none : P.routed T X e = ∅) (h : G.Links e u v) (empty : P.fan T X e u = ∅)
    (hk : K ∈ P.fan T X e v)
    (cheap : P.quoteAt T own e v K - P.quoteAt T own e u K < P.budget a b e / 2) :
    ∃ p U V, P.BookFits T X e p U V ∧ P.oldSpokes T own X e < P.bookValue T own a b e p U V := by
  have fit := lone_move hk (R.fan_card l ev cap he h.symm)
  have gain := lone_gain hk (P.quoteAt T own e u) (P.quoteAt T own e v)
    (P.extraAt T own a b e u v) (P.extraAt T own a b e v u) (P.pagePrice a b)
    (P.budget a b e) (fun t => ⟨P.extraAt_nonneg _ _ _ _ _ _ _ t,
      P.extraAt_nonneg _ _ _ _ _ _ _ t⟩) cheap
  rcases h with h|h
  · refine ⟨true,{K},(P.fan T X e v).erase K,?_,?_⟩
    · simpa only [BookFits,h,empty,off,none,card_empty] using fit
    · simpa only [oldSpokes,bookValue,h,empty,sum_empty,zero_add] using gain
  · refine ⟨true,(P.fan T X e v).erase K,{K},?_,?_⟩
    · simp only [BookFits,h,empty,off,none,card_empty]
      exact ⟨by rw [union_comm,fit.union,union_comm],by rw [inter_comm,fit.inter,inter_comm],
        fit.right,fit.left,fit.parity_right,fit.parity_left⟩
    · simp only [oldSpokes,bookValue,h,empty,sum_empty,add_zero,bookPay]
      rw [inter_comm]
      simpa only [bookPay,spokePay,add_comm,add_assoc,add_left_comm] using gain

end TriangleFree.Forest.Model
