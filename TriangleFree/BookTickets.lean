-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookState

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

abbrev Ticket (G : Graph n m) :=
  (Fin n × Fin 2) ⊕ ((Fin m × G.Page) ⊕ (Fin m × G.Page))

noncomputable def tickets (P : Model G β) (T : Finset (Fin n)) (Y : Selection G) :
    Finset (Ticket G) :=
  ((T ×ˢ (univ : Finset (Fin 2))).filter fun z => z.2.val < 2 - (Y.use z.1).val).disjSum
    ((((P.treeEdges T) ×ˢ (univ : Finset G.Page)).filter fun z => z.2 ∈ Y.U z.1).disjSum
      (((P.treeEdges T) ×ˢ (univ : Finset G.Page)).filter fun z => z.2 ∈ Y.V z.1))

noncomputable def atSlot (G : Graph n m) : Ticket G → Fin n
  | .inl (i,_) => i
  | .inr (.inl (e,K)) => tipId e K
  | .inr (.inr (e,K)) => tipId e K

def atHub (G : Graph n m) : Ticket G → Fin n
  | .inl (i,_) => i
  | .inr (.inl (e,_)) => (G.edge e).1
  | .inr (.inr (e,_)) => (G.edge e).2

noncomputable def ticketEdge (G : Graph n m) : Ticket G → Option (Fin m)
  | .inl _ => none
  | .inr (.inl (e,K)) => some (spokeId e (G.edge e).1 K)
  | .inr (.inr (e,K)) => some (spokeId e (G.edge e).2 K)

noncomputable def ticketPay (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (Y : Selection G) : Ticket G → ℚ
  | .inl _ => 0
  | .inr (.inl (e,K)) => P.w (spokeId e (G.edge e).1 K) +
      (if K ∈ Y.V e then 0 else P.extraAt T own a b e (G.edge e).1 (G.edge e).2 K)
  | .inr (.inr (e,K)) => P.w (spokeId e (G.edge e).2 K) +
      (if K ∈ Y.U e then 0 else P.extraAt T own a b e (G.edge e).2 (G.edge e).1 K)

variable {Y : Selection G}

@[simp] theorem ticket_free {z : Fin 2} :
    Sum.inl (i,z) ∈ P.tickets T Y ↔ i ∈ T ∧ z.val < 2 - (Y.use i).val := by
  simp [tickets]

@[simp] theorem ticket_left :
    Sum.inr (Sum.inl (e,K)) ∈ P.tickets T Y ↔ e ∈ P.treeEdges T ∧ K ∈ Y.U e := by
  simp [tickets]

@[simp] theorem ticket_right :
    Sum.inr (Sum.inr (e,K)) ∈ P.tickets T Y ↔ e ∈ P.treeEdges T ∧ K ∈ Y.V e := by
  simp [tickets]

theorem ticket_sum {α : Type} [AddCommMonoid α] (P : Model G β)
    (T : Finset (Fin n)) (Y : Selection G) (c : Ticket G → α) :
    (∑ z ∈ P.tickets T Y, c z) =
    (∑ i ∈ T, ∑ j ∈ (univ : Finset (Fin 2)).filter (fun j => j.val < 2 - (Y.use i).val),
      c (.inl (i,j))) +
    ∑ e ∈ P.treeEdges T, ((∑ K ∈ Y.U e, c (.inr (.inl (e,K)))) +
      ∑ K ∈ Y.V e, c (.inr (.inr (e,K)))) := by
  simp only [tickets,sum_disjSum,sum_filter,sum_product,sum_add_distrib,sum_ite_mem,
    univ_inter]

end TriangleFree.Forest.Model
