-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageFrame

@[expose] public section

/-! The two virtual-edge comparisons. We keep the actual exterior word
rather than optimizing it on a separate domain with deleted edges. -/
namespace TriangleFree.Forest.Model.Frame
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
  {i j k : Fin n} {e f g : Fin m} {K : G.Page}
  {P : Model G β} {x y : Word m × β} (H : Frame K i j k e f g)
include H

theorem virtual_lower (ex : P.Exchange) (hs : P.Indispensable) (hk : K ∈ P.T)
    (pos : 0 < P.q e + P.q f) :
    ∃ z, P.Valid (del {k}) z ∧ Outside K z ∧
      P.q e + P.q f ≤ P.gain K + P.pay z + P.w e + P.w f - P.w g - P.opt 0 := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le {i,k})
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le {j,k})
  have x0 := H.swap.outside hx
  have y0 := H.outside hy
  rw [P.q_eq H.E,P.q_eq H.F,loss,loss] at pos ⊢
  rcases ex.two (by simpa using H.F.ne) (by simpa using H.E.ne) H.H.ne hx hy with
    ⟨a,b,ha,hb,hp,keep,_⟩ | ⟨a,b,ha,hb,hp,keep,_⟩
  · refine ⟨b,hb,(x0.next y0 keep).2,?_⟩
    rw [H.gain_eq hk hs]
    linarith [P.pay_le ha]
  · obtain ⟨a0,b0⟩ := x0.next y0 keep
    linarith [H.turn.fork ha a0,H.turn.fork hb b0]

theorem virtual_upper (ex : P.EvenExchange) (hs : P.Indispensable) (hk : K ∈ P.T)
    (hy : P.Valid (del {k}) y) (y0 : Outside K y) :
    P.gain K + P.pay y + P.w e + P.w f - P.w g - P.opt 0 ≤ max (P.q e + P.q f) 0 := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le {i,j,k})
  have x0 := H.outside (P.valid_down hx (s := del {j,k}) (by
    intro v
    unfold del
    split
    · rename_i h
      rw [ite_eq_left (Finset.mem_insert_of_mem h)]
    · split <;> norm_num))
  rw [H.gain_eq hk hs]
  rcases P.exchange_triple ex H.H.ne H.F.ne H.E.ne hx hy with
    ⟨a,b,ha,hb,hp,_,_⟩ | ⟨a,b,ha,hb,hp,keep,_⟩
  · apply le_trans _ (le_max_left _ _)
    rw [P.q_eq H.E,P.q_eq H.F,loss,loss]
    linarith [P.pay_le ha,P.pay_le hb]
  · apply le_trans _ (le_max_right _ _)
    obtain ⟨a0,b0⟩ := x0.next y0 keep
    linarith [H.turn.fork ha a0,H.turn.fork hb b0]

omit [Fintype β] in
theorem single_exterior (hx : P.Valid 0 x) (he : x.1 e = false) (hf : x.1 f = true)
    (hg : x.1 g = false) :
    ∃ y, P.Valid (slot i + slot k) y ∧ Outside K y ∧ P.pay y = P.pay x - P.w f := by
  obtain ⟨hy,hp⟩ := P.remove H.F hx hf
  rw [zero_add] at hy
  refine ⟨_,hy,?_,hp⟩
  intro t ht
  simp only [H.eq,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact (put_of_ne (H.E.symm.apart H.F.symm H.H.ne.symm) _ _).trans he
  · exact put_self _ _ _
  · exact (put_of_ne (H.H.apart H.F H.E.ne) _ _).trans hg

/-- An optimum choosing only f forces the opposite-edge price q(f)
to cover this page's entire gain. -/
theorem single_price (ex : P.Exchange) (ev : P.EvenExchange) (hs : P.Indispensable)
    (hk : K ∈ P.T) (strong : P.Strong e) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : x.1 e = false) (hf : x.1 f = true) (hg : x.1 g = false) :
    P.gain K ≤ P.q f := by
  obtain ⟨y,hy,y0,py⟩ := H.single_exterior hx he hf hg
  obtain ⟨z,hz,pz⟩ := P.opt_exists _ (del_le {j,k})
  have z0 := H.outside hz
  have qe := P.q_eq H.E
  unfold loss at qe
  rcases P.exchange_single ev H.H.ne H.F.ne H.E.ne hy hz with
    ⟨a,b,ha,hb,hp,keep,_⟩ | ⟨a,b,ha,hb,hp,keep,_⟩
  · obtain ⟨a0,b0⟩ := y0.next z0 keep
    have le := H.single ex hs hk (strong.2 K hk H.mem).le ha a0
    linarith [hs K hk,H.turn.fork hb b0]
  · obtain ⟨a0,b0⟩ := y0.next z0 keep
    have le := H.virtual_upper ev hs hk ha a0
    have bound := H.swap.fork hb b0
    rcases max_choice (P.q e + P.q f) (0 : ℚ) with h | h <;> rw [h] at le <;>
      linarith [hs K hk,strong.1]

end TriangleFree.Forest.Model.Frame
