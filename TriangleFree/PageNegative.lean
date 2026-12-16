-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageVirtual
public import TriangleFree.PageSplit

@[expose] public section

/-! No third edge with nonnegative virtual price can meet a strong
edge and a second edge covering the gain on the same page. -/
namespace TriangleFree.Forest.Model.Frame
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
  {i j k : Fin n} {e f g : Fin m} {K : G.Page}
  {P : Model G β} (H : Frame K i j k e f g)
include H

theorem third_negative (ex : P.Exchange) (ev : P.EvenExchange) (hs : P.Indispensable)
    (hk : K ∈ P.T) (strong : P.Strong e) (hf : P.gain K ≤ P.q f) :
    P.q g < 0 := by
  have pos := hs K hk
  have gt := strong.2 K hk H.mem
  obtain ⟨x,hx,x0,px⟩ := H.virtual_lower ex hs hk (by linarith)
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le {i,j})
  have y0 := H.turn.outside hy
  rw [P.q_eq H.H,loss]
  rcases P.exchange_deleted ev H.F.ne.symm H.E.ne.symm H.H.ne hx hy with
    ⟨a,b,ha,hb,hp,_,_⟩ | ⟨a,b,ha,hb,hp,keep,_⟩ | ⟨a,b,ha,hb,hp,keep,_⟩
  · have eq := H.turn.gain_eq hk hs
    linarith [P.pay_le ha,P.pay_le hb]
  · obtain ⟨a0,b0⟩ := x0.next y0 keep
    have le := H.swap.flip.single ex hs hk hf ha a0
    linarith [H.swap.flip.fork hb b0]
  · obtain ⟨a0,b0⟩ := x0.next y0 keep
    have le := H.flip.single ex hs hk gt.le ha a0
    linarith [H.flip.fork hb b0]

theorem third_private (ex : P.Exchange) (ev : P.EvenExchange) (hs : P.Indispensable)
    (hk : K ∈ P.T) (strong : P.Strong e) (hf : P.gain K ≤ P.q f) :
    ∀ L ∈ P.T, g ∈ L.val → L = K := by
  intro L hl hgl
  by_contra ne
  exact (H.third_negative ex ev hs hk strong hf).not_ge
    (P.shared_strong ex hs hl hk ne hgl H.turn.mem).1.le

end TriangleFree.Forest.Model.Frame
