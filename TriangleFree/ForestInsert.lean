-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestSlots
public import TriangleFree.PageTriangle

@[expose] public section

/-! Marginal losses of a pair of reserved slots. This argument also
covers tied edges away from the prescribed components. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β)
  {i j k : Fin n} {e f : Fin m} {x : Word m × β}

theorem put_pay (he : x.1 e = false) :
    P.pay (put x.1 e true,x.2) = P.pay x + P.w e := by
  simp [pay, value_put, he, bit]
  ring

theorem put_admits {r s : Vec n} (hx : G.Admits x.1 P.O x.2 r) (h : G.Links e i j)
    (he : x.1 e = false) (hr : ∀ v, s v + (slot i + slot j) v ≤ r v) :
    G.Admits (put x.1 e true) P.O x.2 s := by
  intro v
  rw [degree_put, pair_slots h, he, show bit true = 1 from rfl, show bit false = 0 from rfl]
  linarith [hx v, hr v]

theorem put_pair (h : G.Links e i j) (hx : P.Valid (slot i + slot j) x)
    (he : x.1 e = false) : G.Admits (put x.1 e true) P.O x.2 0 :=
  P.put_admits (x := x) hx.2 h he fun v => by simp

theorem unique_hit {a b : Fin n} {g : Fin m} (h : G.Links f i a) (h' : G.Links g i b)
    {X : Word m} (hx : G.degree X i ≤ 1) (hf : X f = true) (hg : X g = true) : f = g := by
  by_contra hn
  have ht := h'.le_degree (X := put X f false) (by rwa [put_of_ne (Ne.symm hn)])
  rw [degree_put, hf, h.incidence] at ht
  simp [bit] at ht
  linarith

theorem violation (h : G.Links e i j) (hx : P.Valid (slot i + slot j) x)
    (he : x.1 e = false) {K : G.Page} (hK : K ∈ P.T)
    (sel : ∀ t ∈ K.val, put x.1 e true t = true) :
    e ∈ K.val ∧ (P.relax K).Valid 0 (put x.1 e true,x.2) := by
  obtain ⟨a,p,q,hp,hq,hval,xp,_⟩ := h.at_put K (hx.1 K hK) sel
  refine ⟨by simp [hval], ⟨?_,P.put_pair h hx he⟩⟩
  intro L hL selL
  obtain ⟨ne,hl⟩ := Finset.mem_erase.mp hL
  obtain ⟨b,t,u,ht,hu,hvalL,xt,_⟩ := h.at_put L (hx.1 L hl) selL
  have hdeg : G.degree x.1 i ≤ 1 := by
    have hu' := hx.2 i
    simp [slot, h.ne] at hu'
    linarith [P.O.nonneg x.2 i]
  obtain rfl := unique_hit hp ht hdeg xp xt
  obtain rfl := hp.right_eq ht
  obtain rfl := hq.unique hu
  exact ne (Subtype.ext (hvalL.trans hval.symm))

variable [Fintype β]

/-- Every strong or tied edge qualifies. -/
def Eligible (e : Fin m) : Prop :=
  0 < P.q e ∧ ∀ K ∈ P.T, e ∈ K.val → P.gain K ≤ P.q e

def Strong (e : Fin m) : Prop :=
  0 < P.q e ∧ ∀ K ∈ P.T, e ∈ K.val → P.gain K < P.q e

theorem strong_eligible (hs : P.Strong e) : P.Eligible e :=
  ⟨hs.1, fun K hK hke => (hs.2 K hK hke).le⟩

theorem charge (h : G.Links e i j) (hx : P.Valid (slot i + slot j) x)
    (he : x.1 e = false) :
    P.pay x + P.w e ≤ P.opt 0 ∨
    ∃ K ∈ P.T, e ∈ K.val ∧ (∀ t ∈ K.val, put x.1 e true t = true) ∧
      P.pay x + P.w e ≤ P.opt 0 + P.gain K := by
  by_cases hv : G.Avoids P.T (put x.1 e true)
  · left
    rw [← P.put_pay he]
    exact P.pay_le (x := (put x.1 e true,x.2)) (r := 0) ⟨hv,P.put_pair h hx he⟩
  right
  unfold Avoids at hv
  push Not at hv
  obtain ⟨K,hK,sel⟩ := hv
  obtain ⟨hek,hx'⟩ := P.violation h hx he hK sel
  refine ⟨K,hK,hek,sel,?_⟩
  have le : P.pay (put x.1 e true,x.2) ≤ (P.relax K).opt 0 := (P.relax K).pay_le hx'
  rw [P.put_pay he] at le
  unfold gain
  linarith

theorem charge_eligible (h : G.Links e i j) (ht : P.Eligible e)
    (hx : P.Valid (slot i + slot j) x) (he : x.1 e = false) :
    P.pay x + P.w e ≤ P.opt 0 + P.q e := by
  rcases P.charge h hx he with le | ⟨K,hK,hek,_,le⟩
  · linarith [ht.1]
  · linarith [ht.2 K hK hek]

theorem put_opt (h : G.Links e i j) :
    P.opt (del {i,j}) + P.w e ≤ P.opt (slot i + slot j) := by
    obtain ⟨y,hy,hy'⟩ := P.opt_exists _ (del_le {i,j})
    have free := P.deleted hy (i := i) (by simp [del])
    have absent := h.absent free
    have hv : P.Valid (slot i + slot j) (put y.1 e true,y.2) := by
      refine ⟨hy.1.put_free h free,P.put_admits (x := y) hy.2 h absent ?_⟩
      intro v
      by_cases hi : v = i
      · norm_num [slot, del, hi, h.ne]
      by_cases hj : v = j <;> norm_num [slot, del, hi, hj, h.ne.symm]
    have le := P.pay_le hv
    rw [P.put_pay absent] at le
    rwa [hy'] at le

theorem force_strong (h : G.Links e i j) (ht : P.Strong e)
    (hx : P.Valid (slot i + slot j) x)
    (hp : P.pay x = P.opt (slot i + slot j)) : x.1 e = true := by
  cases he : x.1 e
  · have less : P.pay x + P.w e < P.opt 0 + P.q e := by
      rcases P.charge h hx he with le | ⟨K,hK,hek,_,le⟩
      · linarith [ht.1]
      · linarith [ht.2 K hK hek]
    rw [P.q_eq h, loss] at less
    linarith [P.put_opt h]
  · rfl

theorem rho_eq (h : G.Links e i j) (ht : P.Eligible e) :
    P.rho i j = P.loss {i,j} - P.w e := by
  unfold rho loss
  apply le_antisymm
  · linarith [P.put_opt h]
  · obtain ⟨y,hy,hy'⟩ := P.opt_exists _ (pair_le i j)
    cases he : y.1 e
    · have le := P.charge_eligible h ht hy he
      rw [P.q_eq h, loss] at le
      linarith
    · obtain ⟨hv,hp⟩ := P.remove h hy he
      have le := P.pay_le (P.valid_down hv (s := del {i,j}) (fun v => by
        by_cases hi : v = i
        · norm_num [slot, del, hi, h.ne]
        by_cases hj : v = j <;> norm_num [slot, del, hi, hj, h.ne.symm]))
      linarith

end TriangleFree.Forest.Model
