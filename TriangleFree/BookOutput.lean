-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookIncome
public import TriangleFree.BookNames
public import TriangleFree.BookCounts

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {Y : Selection G}

/-- A lone bonus is supported by a spoke at the second endpoint of
the central edge. The first-endpoint spoke is absent from every ticket. -/
theorem Legal.input (leg : P.Legal T Y) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) :
    P.BookInput T own a b d (P.tickets T Y) (atSlot G) (atHub G) (ticketEdge G)
      (P.ticketPay T own a b Y) (fun e => Y.U e ∩ Y.V e) := by
  refine ⟨leg.ticket_fits,leg.ticket_slot,leg.ticket_unique R l ev,?_,?_,leg.ticket_full R l ev⟩
  · intro s hs
    rcases s with ⟨i,z⟩|⟨e,K⟩|⟨e,K⟩
    · exact .inl le_rfl
    · obtain ⟨he,hk⟩ := ticket_left.mp hs
      have leaf := leg.leaf _ he _ (mem_union_left _ hk)
      obtain ⟨mem,w,out,f,g,H⟩ := id leaf
      simp only [atSlot,atHub,ticketEdge,ticketPay,face,H.tip_id,extraAt,
        H.spoke_id,H.flip.spoke_id]
      by_cases other : K ∈ Y.V e
      · exact .inl (by simp [other])
      by_cases center : (G.edge e).2 = a ∧ (G.edge e).1 = b
      · obtain ⟨rfl,rfl⟩ := center
        have eq := H.E.unique R.edge
        refine .inr ⟨K,g,f,by rw [← eq]; exact H.flip,mem,out,rfl,rfl,?_,?_⟩
        · intro t ht te
          exact other (leg.ticket_mem_right R l ev t ht e K he leaf (by rwa [H.flip.spoke_id]))
        simp only [other,↓reduceIte,and_self]
        rw [← eq]
      exact .inl (by simp [other,center])
    · obtain ⟨he,hk⟩ := ticket_right.mp hs
      have leaf := leg.leaf _ he _ (mem_union_right _ hk)
      obtain ⟨mem,w,out,f,g,H⟩ := id leaf
      simp only [atSlot,atHub,ticketEdge,ticketPay,face,H.tip_id,extraAt,
        H.spoke_id,H.flip.spoke_id]
      by_cases other : K ∈ Y.U e
      · exact .inl (by simp [other])
      by_cases center : (G.edge e).1 = a ∧ (G.edge e).2 = b
      · obtain ⟨rfl,rfl⟩ := center
        have eq := H.E.unique R.edge.symm
        refine .inr ⟨K,f,g,by rw [← eq]; exact H,mem,out,rfl,rfl,?_,?_⟩
        · intro t ht te
          exact other (leg.ticket_mem R l ev t ht e K he leaf (by rwa [H.spoke_id]))
        simp only [other,↓reduceIte,and_self]
        rw [← eq]
      exact .inl (by simp [other,center])
  · intro e he K hk
    obtain ⟨m,_,_,_,_,H⟩ := leg.leaf _ he _ (mem_union_left _ (mem_inter.mp hk).1)
    exact ⟨m,H.mem⟩

theorem Legal.upper (leg : P.Legal T Y) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) {x : Word m × β}
    (valid : P.Valid (fun i => (P.bookLoad T Y i : ℚ)) x)
    (miss : Blank (P.removed T) x.1) :
    P.pay x + P.bookScore T own a b Y ≤ P.opt 0 := by
  rw [← show demand T (atSlot G) (P.tickets T Y) = (fun i => (P.bookLoad T Y i : ℚ))
    from funext leg.ticket_load] at valid
  have bound := (leg.input R l ev).upper R l ev valid miss Y.p leg.ticket_parity
  rw [← P.book_income T own a b Y]
  linarith only [bound]

end TriangleFree.Forest.Model
