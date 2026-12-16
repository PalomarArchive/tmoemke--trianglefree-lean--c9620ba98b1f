-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookTickets

@[expose] public section

/-! A selected leaf spoke determines its book, its side and its page.
We use the all-true word only to index all available spokes. It need
not satisfy any degree or triangle constraint. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {K : G.Page} {Y : Selection G}

theorem Legal.ticket_slot (leg : P.Legal T Y) (s : Ticket G) (hs : s ∈ P.tickets T Y) :
    P.Restores T (atSlot G s) (atHub G s) (ticketEdge G s) := by
  rcases s with ⟨i,z⟩|⟨e,K⟩|⟨e,K⟩
  · exact .inl ⟨rfl,rfl,(ticket_free.mp hs).1⟩
  · obtain ⟨he,hk⟩ := ticket_left.mp hs
    obtain ⟨mem,w,out,f,g,H⟩ := leg.leaf _ he _ (mem_union_left _ hk)
    simp only [atSlot,atHub,ticketEdge,H.tip_id,H.spoke_id]
    exact .inr ⟨e,f,g,K,_,rfl,H,mem,he,out⟩
  · obtain ⟨he,hk⟩ := ticket_right.mp hs
    obtain ⟨mem,w,out,f,g,H⟩ := leg.leaf _ he _ (mem_union_right _ hk)
    simp only [atSlot,atHub,ticketEdge,H.tip_id,H.flip.spoke_id]
    exact .inr ⟨e,g,f,K,_,rfl,H.flip,mem,he,out⟩

omit [Fintype β] in
theorem LeafOn.all_fans (hk : P.LeafOn T e K) :
    K ∈ P.fan T (fun _ => true) e (G.edge e).1 ∧
    K ∈ P.fan T (fun _ => true) e (G.edge e).2 := by
  obtain ⟨mem,_,out,_,_,H⟩ := hk
  exact ⟨H.fan_iff.mpr ⟨mem,out,rfl⟩,H.flip.fan_iff.mpr ⟨mem,out,rfl⟩⟩

theorem Legal.ticket_name (leg : P.Legal T Y) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (s : Ticket G) (hs : s ∈ P.tickets T Y)
    (he : e ∈ P.treeEdges T) (hk : K ∈ P.fan T (fun _ => true) e u)
    (eq : ticketEdge G s = some (spokeId e u K)) :
    s = if u = (G.edge e).1 then .inr (.inl (e,K)) else .inr (.inr (e,K)) := by
  rcases s with free|⟨f,L⟩|⟨f,L⟩
  · simp [ticketEdge] at eq
  · obtain ⟨hf,hl⟩ := ticket_left.mp hs
    have mem := (leg.leaf _ hf _ (mem_union_left _ hl)).all_fans.1
    obtain ⟨rfl,rfl,rfl⟩ := R.spoke_inj l ev hf he mem hk (Option.some.inj eq)
    simp
  · obtain ⟨hf,hl⟩ := ticket_right.mp hs
    have mem := (leg.leaf _ hf _ (mem_union_right _ hl)).all_fans.2
    obtain ⟨rfl,rfl,rfl⟩ := R.spoke_inj l ev hf he mem hk (Option.some.inj eq)
    simp [(G.ordered _).ne.symm]

theorem Legal.ticket_unique (leg : P.Legal T Y) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (s : Ticket G) (hs : s ∈ P.tickets T Y)
    (t : Ticket G) (ht : t ∈ P.tickets T Y) (e : Fin m)
    (se : ticketEdge G s = some e) (te : ticketEdge G t = some e) : s = t := by
  rcases t with free|⟨f,K⟩|⟨f,K⟩
  · simp [ticketEdge] at te
  · obtain ⟨hf,hk⟩ := ticket_left.mp ht
    have mem := (leg.leaf _ hf _ (mem_union_left _ hk)).all_fans.1
    simpa using leg.ticket_name R l ev s hs hf mem (se.trans te.symm)
  · obtain ⟨hf,hk⟩ := ticket_right.mp ht
    have mem := (leg.leaf _ hf _ (mem_union_right _ hk)).all_fans.2
    simpa [(G.ordered f).ne.symm] using leg.ticket_name R l ev s hs hf mem (se.trans te.symm)

theorem Legal.ticket_mem (leg : P.Legal T Y) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (s : Ticket G) (hs : s ∈ P.tickets T Y)
    (e : Fin m) (K : G.Page) (he : e ∈ P.treeEdges T) (hk : P.LeafOn T e K)
    (left : ticketEdge G s = some (spokeId e (G.edge e).1 K)) : K ∈ Y.U e := by
  rw [leg.ticket_name R l ev s hs he hk.all_fans.1 left,ite_eq_left rfl] at hs
  exact (ticket_left.mp hs).2

theorem Legal.ticket_mem_right (leg : P.Legal T Y) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (s : Ticket G) (hs : s ∈ P.tickets T Y)
    (e : Fin m) (K : G.Page) (he : e ∈ P.treeEdges T) (hk : P.LeafOn T e K)
    (right : ticketEdge G s = some (spokeId e (G.edge e).2 K)) : K ∈ Y.V e := by
  rw [leg.ticket_name R l ev s hs he hk.all_fans.2 right,ite_eq_right (G.ordered e).ne.symm] at hs
  exact (ticket_right.mp hs).2

theorem Legal.ticket_full (leg : P.Legal T Y) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (s : Ticket G) (hs : s ∈ P.tickets T Y)
    (t : Ticket G) (ht : t ∈ P.tickets T Y) (w : Fin n) (out : w ∉ T)
    (i j : Fin n) (e r z : Fin m) (K : G.Page) (H : Frame K w i j e r z)
    (hk : K ∈ P.T) (he : e ∈ P.treeEdges T)
    (sr : ticketEdge G s = some r) (tz : ticketEdge G t = some z) : K ∈ Y.U e ∩ Y.V e := by
  rcases H.E with h|h
  · have leaf : P.LeafOn T e K := ⟨hk,w,out,r,z,by rw [h]; exact H⟩
    refine mem_inter.mpr ⟨leg.ticket_mem R l ev t ht e K he leaf ?_,
      leg.ticket_mem_right R l ev s hs e K he leaf ?_⟩
    · simpa only [h,H.spoke_id] using tz
    · simpa only [h,H.flip.spoke_id] using sr
  · have leaf : P.LeafOn T e K := ⟨hk,w,out,z,r,by rw [h]; exact H.flip⟩
    refine mem_inter.mpr ⟨leg.ticket_mem R l ev s hs e K he leaf ?_,
      leg.ticket_mem_right R l ev t ht e K he leaf ?_⟩
    · simpa only [h,H.flip.spoke_id] using sr
    · simpa only [h,H.spoke_id] using tz

end TriangleFree.Forest.Model
