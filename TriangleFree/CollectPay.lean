-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectLeaf

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical

/-- Each extra is paid on a single spoke and refunded at a shared tip. -/
theorem book_pay_expansion {α : Type} [DecidableEq α] (p : Bool) (U V : Finset α)
    (X Y η θ D : α → ℚ) (q : ℚ) :
    bookPay p U V X Y η θ D q = bit p * (q / 2) +
      ((∑ K ∈ U, (X K + η K)) + (∑ K ∈ V, (Y K + θ K))) -
      (bit p * ∑ K ∈ U ∩ V, D K) - (∑ K ∈ U ∩ V, (η K + θ K)) := by
  simp only [bookPay, spokePay, sum_add_distrib]
  rw [← sum_inter_add_sum_sdiff U V η, ← sum_inter_add_sum_sdiff V U θ, inter_comm V U]
  ring

variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]

theorem piece_pay (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (X : Word m) :
    P.pieceValue T own a b e (P.decodeBook T e X) =
    bit (X e) * (P.budget a b e / 2) +
      ((∑ K ∈ P.fan T X e (G.edge e).1, (P.quoteAt T own e (G.edge e).1 K +
        P.extraAt T own a b e (G.edge e).1 (G.edge e).2 K)) +
       (∑ K ∈ P.fan T X e (G.edge e).2, (P.quoteAt T own e (G.edge e).2 K +
        P.extraAt T own a b e (G.edge e).2 (G.edge e).1 K))) -
      (bit (X e) * ∑ K ∈ P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2, P.pagePrice a b K) -
      (∑ K ∈ P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2,
        (P.extraAt T own a b e (G.edge e).1 (G.edge e).2 K +
          P.extraAt T own a b e (G.edge e).2 (G.edge e).1 K)) := by
  simp only [pieceValue, decodeBook, bookValue]
  exact book_pay_expansion _ _ _ _ _ _ _ _ _

end TriangleFree.Forest.Model
