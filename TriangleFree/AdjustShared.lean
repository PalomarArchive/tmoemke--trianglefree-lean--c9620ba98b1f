-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustReserve

@[expose] public section

/-! Charge two distinct pages after deleting the same exterior vertex.
The transfer estimates pay an extra rebate for each page. The split
outcome restores both paths while leaving that vertex unavailable. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]

theorem shared_reserved (P : Model G β) {u v x y b : Fin n} {e f g i j : Fin m}
    {K L : G.Page} (l : P.Laws) (H : Frame K x u v e f g) (J : Frame L y u v e i j)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L) (bu : b ≠ u) (bv : b ≠ v)
    (bx : b ≠ x) (by' : b ≠ y) (r : ℚ) (hr : 0 ≤ r)
    (ek : P.loss {b,x,u,v} ≤ P.loss {x,u,v} + P.z b - r)
    (el : P.loss {b,y,u,v} ≤ P.loss {y,u,v} + P.z b - r) :
    P.gain K + P.gain L + 2*r ≤ 2*P.w e - P.loss {b,u,v} + P.z b := by
  have xy : x ≠ y := by
    rintro rfl
    have eq := J.eq
    rw [J.F.unique H.F,J.H.unique H.H] at eq
    exact ne (Subtype.ext (H.eq.trans eq.symm))
  obtain ⟨X,hX,pX⟩ := P.opt_exists _ (del_le {x,b,u,v})
  obtain ⟨Y,hY,pY⟩ := P.opt_exists _ (del_le {y,b,u,v})
  rw [insert_comm b x] at ek
  rw [insert_comm b y] at el
  unfold z loss at ek el ⊢
  have k := H.gain_eq hk l.pages
  have m' := J.gain_eq hl l.pages
  rcases l.exchange.two (s := {b,u,v}) (by simp [bx.symm,H.H.ne,H.F.ne])
    (by simp [by'.symm,J.H.ne,J.F.ne]) xy hX hY with
      ⟨s,t,hs,ht,pay,_⟩ | ⟨s,t,hs,ht,pay,_⟩
  · have eq : insert x (insert y ({b,u,v} : Finset _)) = {b,x,u,v,y} := by
      ext w
      simp only [mem_insert,mem_singleton]
      tauto
    rw [eq] at hs
    obtain ⟨z,hz,pz⟩ := P.square_reserved H.H H.F J.H.symm J.F.symm H.E.ne xy bx bu bv by' hs
    linarith only [ek,el,k,m',pX,pY,pay,pz,P.pay_le hz,P.pay_le ht]
  · have h₁ := P.path_reserved H.E H.H.symm J.F.symm H.F.ne.symm J.H.ne.symm xy bu bv hs
    rw [add_assoc,add_comm (slot x),← add_assoc] at ht
    have h₂ := P.path_reserved H.E J.H.symm H.F.symm J.F.ne.symm H.H.ne.symm xy.symm bu bv ht
    linarith only [ek,el,k,m',pX,pY,pay,h₁,h₂,l.pages K hk,l.pages L hl,hr]

end TriangleFree.Forest.Model
