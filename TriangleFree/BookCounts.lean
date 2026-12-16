-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookTickets

@[expose] public section

/-! A free ticket releases one reservation at its hub. A spoke ticket
uses one reservation at its tip and contributes one to the parity at
its hub. Counting the same tickets in these two ways gives precisely
the book load and the parity equations for the argument list. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {Y : Selection G}
    {i : Fin n} {e : Fin m}

theorem free_slots_count : ∀ q : Fin 3,
    ((univ : Finset (Fin 2)).filter fun j => j.val < 2 - q.val).card = 2 - q.val := by
  decide

theorem free_ticket_total (T : Finset (Fin n)) (Y : Selection G) (v : Fin n) :
    (∑ i ∈ T, ∑ _j ∈ (univ : Finset (Fin 2)).filter (fun j => j.val < 2 - (Y.use i).val),
      if i = v then (1 : ℕ) else 0) = if v ∈ T then 2 - (Y.use v).val else 0 := by
  simp only [sum_const,nsmul_eq_mul,free_slots_count,Nat.cast_id,mul_ite,mul_one,mul_zero]
  simp

theorem ticket_slot_count (P : Model G β) (T : Finset (Fin n)) (Y : Selection G) (i : Fin n) :
    ((P.tickets T Y).filter (fun z => atSlot G z = i)).card =
      (if i ∈ T then 2 - (Y.use i).val else 0) +
      ∑ e ∈ P.treeEdges T, tips e i (Y.U e) (Y.V e) := by
  rw [card_filter,P.ticket_sum]
  refine congrArg₂ (· + ·) (free_ticket_total T Y i) ?_
  simp only [atSlot,tips,card_filter]
  rfl

theorem Legal.tip_out (leg : P.Legal T Y) (he : e ∈ P.treeEdges T) (hi : i ∈ T) :
    tips e i (Y.U e) (Y.V e) = 0 := by
  have empty (A : Finset G.Page) (sub : A ⊆ Y.U e ∪ Y.V e) :
      A.filter (fun K => tipId e K = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro K hk
    obtain ⟨sel,eq⟩ := mem_filter.mp hk
    obtain ⟨_,w,out,_,_,H⟩ := leg.leaf _ he _ (sub sel)
    rw [H.tip_id] at eq
    exact out (eq.symm ▸ hi)
  rw [tips,empty _ subset_union_left,empty _ subset_union_right,card_empty,zero_add]

theorem Legal.ticket_here (leg : P.Legal T Y) (hi : i ∈ T) :
    ((P.tickets T Y).filter (fun z => atSlot G z = i)).card = 2 - (Y.use i).val := by
  rw [ticket_slot_count,ite_eq_left hi,sum_eq_zero (fun e he => leg.tip_out he hi),add_zero]

theorem Legal.ticket_fits (leg : P.Legal T Y) : FitsTree T (atSlot G) (P.tickets T Y) := by
  intro i hi
  rw [leg.ticket_here hi]
  exact Nat.sub_le _ _

theorem Legal.ticket_load (leg : P.Legal T Y) (i : Fin n) :
    demand T (atSlot G) (P.tickets T Y) i = (P.bookLoad T Y i : ℚ) := by
  rw [demand_apply,bookLoad]
  by_cases hi : i ∈ T
  · have bound : (Y.use i).val ≤ 2 := by omega
    rw [ite_eq_left hi,ite_eq_left hi,leg.ticket_here hi,Nat.cast_sub bound]
    norm_num
  rw [ite_eq_right hi,ite_eq_right hi,ticket_slot_count,ite_eq_right hi,zero_add]

theorem ticket_hub_count (P : Model G β) (T : Finset (Fin n)) (Y : Selection G) (v : Fin n) :
    (∑ z ∈ P.tickets T Y, if atHub G z = v then (1 : ℕ) else 0) =
      (if v ∈ T then 2 - (Y.use v).val else 0) +
      ∑ e ∈ P.treeEdges T, arm G v e (Y.U e) (Y.V e) := by
  rw [P.ticket_sum]
  refine congrArg₂ (· + ·) (free_ticket_total T Y v) ?_
  refine sum_congr rfl fun e _ => ?_
  change (∑ _K ∈ Y.U e, if (G.edge e).1 = v then (1 : ℕ) else 0) +
    (∑ _K ∈ Y.V e, if (G.edge e).2 = v then 1 else 0) = _
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_ite,mul_one,mul_zero,arm]

theorem Legal.ticket_parity (leg : P.Legal T Y) (v : Fin n) :
    Even ((∑ z ∈ P.tickets T Y, if atHub G z = v then 1 else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (Y.p e).toNat) := by
  rw [P.ticket_hub_count]
  by_cases hv : v ∈ T
  · rw [ite_eq_left hv,Nat.even_iff]
    have h := leg.parity v hv
    rw [sum_add_distrib,Nat.even_iff] at h
    omega
  rw [ite_eq_right hv,zero_add,← sum_add_distrib]
  have zero (e) (he : e ∈ P.treeEdges T) :
      arm G v e (Y.U e) (Y.V e) + countAt G v e * (Y.p e).toNat = 0 := by
    obtain ⟨_,h1,h2⟩ := mem_treeEdges.mp he
    have left : (G.edge e).1 ≠ v := fun eq => hv (eq ▸ h1)
    have right : (G.edge e).2 ≠ v := fun eq => hv (eq ▸ h2)
    simp [arm,countAt,left,right]
  rw [sum_eq_zero zero]
  exact ⟨0,rfl⟩

end TriangleFree.Forest.Model
