-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustSpoke
public import TriangleFree.AdjustRoot
public import TriangleFree.AdjustLong

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v x y : Fin n} {U : Finset (Fin n)}
    {d e f g h i j : Fin m} {K L : G.Page}

/-- If the split alternative would let both solutions insert a path of
weight exceeding their average loss, the two deleted tips can be joined. -/
theorem Laws.join_deletions (l : P.Laws) (bu : b ∉ U) (xu : x ∉ U) (bx : b ≠ x)
    (w : ℚ) (path : ∀ z, P.Valid (del U + slot b + slot x) z → P.pay z + w ≤ P.opt 0)
    (high : P.loss (insert b U) + P.loss (insert x U) < 2*w) :
    P.loss (insert b (insert x U)) ≤ P.loss (insert b U) + P.loss (insert x U) - P.loss U := by
  obtain ⟨s,hs,ps⟩ := P.opt_exists _ (del_le (insert b U))
  obtain ⟨t,ht,pt⟩ := P.opt_exists _ (del_le (insert x U))
  unfold loss at high ⊢
  rcases l.exchange.two bu xu bx hs ht with ⟨c,z,hc,hz,pay,_⟩ | ⟨c,z,hc,hz,pay,_⟩
  · linarith only [ps,pt,pay,P.pay_le hc,P.pay_le hz]
  · linarith only [ps,pt,pay,high,path c hc,path z hz]

theorem detour_high (J : Frame L x u v e f i) (l : P.Laws) (hl : L ∈ P.T)
    (ba : G.Links d b a) (strong : P.Strong d) (par : P.Parent v u)
    (weak : ¬P.Eligible i) (le : P.z a ≤ P.z u)
    (left : P.loss (insert b U) = P.loss U + P.z b - P.rebate a b)
    (right : P.loss (insert x U) ≤ P.loss U + P.loss {x,u,v} - P.loss {u,v}) :
    P.loss (insert b U) + P.loss (insert x U) <
      2*(P.w d + (P.loss U - P.z a) + P.w f) := by
  have eq := J.gain_eq hl l.pages
  have rho := P.rho_eq J.E (l.prices par J.E).1
  rw [(l.prices par J.E).2.1] at rho
  have ord := J.spoke_order l hl weak par
  have center := strong.1
  rw [P.q_eq ba.symm] at center
  unfold rebate at left
  unfold loss at rho left right center ⊢
  linarith only [left,right,le,eq,rho,ord,center,l.pages L hl]

end TriangleFree.Forest.Model
