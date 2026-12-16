-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageFrame
public import TriangleFree.PageSplit

@[expose] public section

/-! If an optimum contains the two spokes of a strong edge but omits
that edge, another page supplies the remaining sides of a square already
in that very optimum. Preservation uses absence from both inputs. -/
namespace TriangleFree.Forest.Model.Frame
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type}
  {i j k : Fin n} {e f g : Fin m} {K : G.Page}
  {P : Model G β} {x : Word m × β} (H : Frame K i j k e f g)
include H

theorem fork_exterior (hx : P.Valid 0 x) (he : x.1 e = false) (hf : x.1 f = true)
    (hg : x.1 g = true) :
    ∃ y, P.Valid (del {i} + slot j + slot k) y ∧ Outside K y ∧
      P.pay y = P.pay x - P.w f - P.w g ∧ ∀ t, x.1 t = false → y.1 t = false := by
  obtain ⟨hy,hp⟩ := P.remove H.F hx hf
  obtain ⟨hz,hq⟩ := P.remove H.H hy (by
    simp only [put_of_ne (H.H.apart H.F H.E.ne)]
    exact hg)
  have eq : del {i} + slot j + slot k = 0 + (slot i + slot k) + (slot i + slot j) := by
    rw [del_single,zero_add]
    ac_rfl
  rw [eq]
  refine ⟨_,hz,?_,hq.trans (by rw [hp]),?_⟩
  · intro t ht
    simp only [H.eq,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · simp [put_of_ne (H.E.apart H.H.symm H.F.ne.symm),
        put_of_ne (H.E.symm.apart H.F.symm H.H.ne.symm),he]
    · simp [put_of_ne (H.F.apart H.H H.E.ne.symm)]
    · exact put_self _ _ _
  · intro t ht
    have nf : t ≠ f := by rintro rfl; simp [ht] at hf
    have ng : t ≠ g := by rintro rfl; simp [ht] at hg
    simp [put_of_ne ng,put_of_ne nf,ht]

variable [Fintype β]

theorem forced_square (ev : P.EvenExchange) (hs : P.Indispensable)
    (hk : K ∈ P.T) (strong : P.Strong e) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : x.1 e = false) (hf : x.1 f = true) (hg : x.1 g = true) :
    ∃ L ∈ P.T, L ≠ K ∧ ∃ a s t, a ≠ i ∧ Frame L a j k e s t ∧
      x.1 s = true ∧ x.1 t = true := by
  obtain ⟨y,hy,y0,py,sub⟩ := H.fork_exterior hx he hf hg
  obtain ⟨z,hz,pz⟩ := P.opt_exists _ (del_le {j,k})
  have z0 := H.outside hz
  have gt := strong.2 K hk H.mem
  have pos := hs K hk
  rw [P.q_eq H.E,loss] at gt
  rcases P.exchange_fork ev H.H.ne H.F.ne H.E.ne hy hz with
    ⟨a,b,ha,hb,hp,keep,_⟩ | ⟨a,b,ha,hb,hp,keep,_⟩ | ⟨a,b,ha,hb,hp,keep,_⟩
  · have a0 := (y0.next z0 keep).1
    have pay : P.opt 0 < P.pay a + P.w e := by
      linarith [P.pay_le hb,H.gain_eq hk hs]
    rcases P.charge H.E ha (a0 e H.mem) with h | ⟨L,hl,_,sel,_⟩
    · exact (pay.not_ge h).elim
    obtain ⟨v,t,s,ht,hs',eq,at',as'⟩ := H.E.at_put L (ha.1 L hl) sel
    have ne : L ≠ K := by
      rintro rfl
      have := a0 t (by simp [eq])
      simp [this] at at'
    have ni : v ≠ i := by
      rintro rfl
      have := a0 f H.swap.mem
      rw [hs'.unique H.F.symm] at as'
      simp [this] at as'
    refine ⟨L,hl,ne,v,s,t,ni,⟨H.E,hs'.symm,ht.symm,by rw [eq,Finset.pair_comm t s]⟩,?_,?_⟩
    · cases h : x.1 s
      · have hk' := P.deleted hz (i := k) (by simp [del])
        have := (keep s (sub s h) (hs'.absent hk')).1
        simp [this] at as'
      · rfl
    · cases h : x.1 t
      · have hj := P.deleted hz (i := j) (by simp [del])
        have := (keep t (sub t h) (ht.absent hj)).1
        simp [this] at at'
      · rfl
  · obtain ⟨a0,b0⟩ := y0.next z0 keep
    linarith [H.swap.fork ha a0,H.turn.fork hb b0]
  · obtain ⟨a0,b0⟩ := y0.next z0 keep
    linarith [H.turn.fork ha a0,H.swap.fork hb b0]

end TriangleFree.Forest.Model.Frame
