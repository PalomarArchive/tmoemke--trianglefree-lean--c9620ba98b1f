-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AssignCost

@[expose] public section

/-! A repeated terminal pays for its unique assigned rebate. For a
pendant charge this follows by restoring the leaf. The distinguished
endpoint uses the stronger central bound. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i p : Fin n} {T : Finset (Fin n)} {e : Fin m}
    {own : Fin m → Fin n} {x : Word m × β}

/-- If an edge owned by i joins it to p, all other charges at i vanish
provided that the chosen neighbor at the distinguished vertex is b. -/
theorem Assigns.unique_fee (o : P.Assigns T a b own) (h : G.Links e i p)
    (adj : P.Adj i p) (hp : p ∈ T) (rule : i = a → p = b)
    (mem : e ∈ (P.treeEdges T).filter (fun f => own f = i)) :
    P.assigned T own i = P.fee i p := by
  rw [assigned,sum_eq_single_of_mem e mem,P.link_rebate h,fee]
  intro f hf ne
  obtain ⟨ft,owner⟩ := mem_filter.mp hf
  rcases o f ft with ⟨_,q,tip⟩|⟨eq,hf⟩|zero
  · rw [owner] at tip
    have pq := tip.only p hp adj
    subst q
    exact (ne (tip.link.unique h)).elim
  · have ia := owner.symm.trans eq
    clear eq owner
    rw [ia,rule ia] at h
    exact (ne (hf.unique h)).elim
  · exact zero

theorem Assigns.point (o : P.Assigns T a b own) (l : P.Laws) (ev : P.EvenExchange)
    (ab : P.Adj a b) (_ha : a ∈ T) (hb : b ∈ T) (tree : P.Tree T) (hi : i ∈ T)
    (hx : P.Valid (holes T i i) x) (le : i = a → P.extra T x i i ≤ -P.rebate a b) :
    P.pay x ≤ P.opt (del T) + P.assigned T own i := by
  have settled := tree.settled l ev
  by_cases zero : ∀ f ∈ (P.treeEdges T).filter (fun f => own f = i),
      P.rebate (G.edge f).1 (G.edge f).2 = 0
  · rw [assigned,sum_eq_zero zero,sub_zero]
    have low := settled.safe i hi i hi x hx (GoodPair.self P x i)
    rw [extra,P.rho_self] at low
    linarith
  push Not at zero
  obtain ⟨e,mem,pos⟩ := zero
  obtain ⟨et,owner⟩ := mem_filter.mp mem
  rcases o e et with ⟨no,p,tip⟩|⟨eq,h⟩|z
  · rw [owner] at tip
    have ia : i ≠ a := by
      intro eq
      subst a
      have bp := tip.only b hb ab
      subst p
      exact no tip.link
    rw [o.unique_fee tip.link tip.adj tip.parent (fun eq => (ia eq).elim) mem,
      ← settled.price i p e tip]
    rw [holes,← erase_slots hi] at hx
    exact P.pay_le hx
  · have ia := owner.symm.trans eq
    clear eq owner
    subst a
    rw [o.unique_fee h ab hb (fun _ => rfl) mem,fee]
    specialize le rfl
    rw [extra,P.rho_self] at le
    linarith
  · exact (pos z).elim

end TriangleFree.Forest.Model
