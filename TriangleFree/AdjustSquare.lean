-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustReserve

@[expose] public section

/-! A charged pair of triangles can be compared to the four-cycle
on their spokes, keeping the opposite central endpoint deleted. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β] (P : Model G β)
  {a b x u v : Fin n} {e h g f i : Fin m} {K L : G.Page}

theorem square_charge (l : P.Laws) (H : Frame K a u v e h g) (J : Frame L x u v e f i)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (ba : b ≠ a) (bu : b ≠ u) (bv : b ≠ v)
    (bx : b ≠ x) (ax : a ≠ x) (r : ℚ)
    (bound : P.loss {b,a,x,u,v} ≤ P.loss {a,u,v} + P.loss {x,u,v} - P.loss {u,v} + P.z b - r) :
    P.gain K + P.gain L + r ≤ P.q e := by
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le {b,a,x,u,v})
  rw [insert_comm x u,pair_comm x v] at hy
  obtain ⟨y2,hz,pz⟩ :=
    P.square_reserved H.H H.F J.H.symm J.F.symm H.E.ne ax ba bu bv bx hy
  rw [H.gain_eq hk l.pages,J.gain_eq hl l.pages,P.q_eq H.E]
  unfold z loss at bound
  unfold loss
  linarith only [bound,py,pz,P.pay_le hz]

end TriangleFree.Forest.Model
