-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookTickets

@[expose] public section

/-! Free slots leave exactly half the hub price per occupied unit.
A spoke earns the bonus precisely when its mate is absent. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]

theorem ticket_bonus {α : Type} [DecidableEq α] (U V : Finset α) (f : α → ℚ) :
    (∑ k ∈ U, if k ∈ V then 0 else f k) = ∑ k ∈ U \ V, f k := by
  have eq : U \ V = U.filter (fun k => k ∉ V) := by ext; simp
  rw [eq,sum_filter]
  simp only [ite_not]

theorem ticket_fee (x : ℚ) (t : Fin 3) :
    (∑ _j ∈ (univ : Finset (Fin 2)).filter (fun j => j.val < 2 - t.val), x / 2) =
      x - x / 2 * t.val := by
  have cnt : ∀ z : Fin 3,
      ((univ : Finset (Fin 2)).filter (fun j => j.val < 2 - z.val)).card = 2 - z.val :=
    by decide
  rw [sum_const,nsmul_eq_mul,cnt t,Nat.cast_sub (show t.val ≤ 2 by omega)]
  norm_num
  ring

theorem book_income (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (Y : Selection G) :
    (∑ z ∈ P.tickets T Y, P.ticketPay T own a b Y z) +
      (∑ v ∈ T, P.assigned T own v) -
      (∑ z ∈ P.tickets T Y, P.assigned T own (atHub G z) / 2) +
      (∑ e ∈ P.treeEdges T, bit (Y.p e) * (P.budget a b e / 2 -
        ∑ K ∈ Y.U e ∩ Y.V e, P.pagePrice a b K)) = P.bookScore T own a b Y := by
  rw [P.ticket_sum,P.ticket_sum]
  simp only [ticketPay,atHub,ticket_fee,sum_const_zero,zero_add,bookScore,bookValue,
    bookPay,spokePay,quoteAt,sum_add_distrib,sum_sub_distrib,ticket_bonus]
  ring

end TriangleFree.Forest.Model
