-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchConnected

@[expose] public section

/-! A four-edge insertion through three deleted vertices and the
two-tip deletion estimate for pages with a common edge. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    (P : Model G β) {b a u v x : Fin n} {d h e f g i : Fin m}
    {y : Word m × β} {K L : G.Page}

theorem long_path (ba : G.Links d b a) (au : G.Links h a u) (uv : G.Links e u v)
    (vx : G.Links f v x) (bu : b ≠ u) (bv : b ≠ v) (_bx : b ≠ x) (av : a ≠ v)
    (ax : a ≠ x) (ux : u ≠ x) (hy : P.Valid (del {a,u,v} + slot b + slot x) y) :
    P.pay y + P.w d + P.w h + P.w e + P.w f ≤ P.opt 0 := by
  have ha := P.deleted hy (i := a) (by simp [del,slot,ba.ne.symm,ax])
  have hu := P.deleted hy (i := u) (by simp [del,slot,bu.symm,ux])
  have hv := P.deleted hy (i := v) (by simp [del,slot,bv.symm,vx.ne])
  have eq : del {a,u,v} + slot b + slot x =
      (0 + del {u,v} + slot a + slot x) + (slot b + slot a) := by
    rw [del_insert_slot (by simp [au.ne,av]),zero_add]
    ac_rfl
  rw [eq] at hy
  obtain ⟨hz,pz⟩ := P.place ba hy (ba.symm.absent ha) (hy.1.put_free ba.symm ha)
  have hu' : G.degree (put y.1 d true) u ≤ 0 := by
    rw [ba.degree_away _ bu.symm au.ne.symm]
    exact hu
  have hv' : G.degree (put y.1 d true) v ≤ 0 := by
    rw [ba.degree_away _ bv.symm av.symm]
    exact hv
  obtain ⟨hw,pw⟩ := P.path uv au.symm vx av.symm ux ax hz hu' hv'
  linarith only [P.pay_le hw,pw,pz]

theorem two_tips (l : P.Laws) (H : Frame K a u v e h g) (J : Frame L x u v e f i)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (ax : a ≠ x) :
    P.loss {a,x,u,v} ≤ P.loss {a,u,v} + P.loss {x,u,v} - P.loss {u,v} := by
  obtain ⟨s,hs,ps⟩ := P.opt_exists _ (del_le {a,u,v})
  obtain ⟨t,ht,pt⟩ := P.opt_exists _ (del_le {x,u,v})
  rcases l.exchange.two (by simp [H.H.ne,H.F.ne]) (by simp [J.H.ne,J.F.ne])
    ax hs ht with ⟨c,d,hc,hd,pay,_⟩ | ⟨c,d,hc,hd,pay,_⟩
  · unfold loss
    linarith only [ps,pt,pay,P.pay_le hc,P.pay_le hd]
  · have one := P.path_bound H.E H.H.symm J.F.symm H.F.ne.symm J.H.ne.symm ax hc
    rw [add_assoc,add_comm (slot a),← add_assoc] at hd
    have two := P.path_bound H.E J.H.symm H.F.symm J.F.ne.symm H.H.ne.symm ax.symm hd
    linarith only [ps,pt,pay,one,two,H.gain_eq hk l.pages,J.gain_eq hl l.pages,
      l.pages K hk,l.pages L hl]

end TriangleFree.Forest.Model
