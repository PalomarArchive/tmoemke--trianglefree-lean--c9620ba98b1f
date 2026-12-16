-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestInsert

@[expose] public section

/-! No double charge of a single page in the reservation exchange.
A strong edge with an unmarked end has zero rebate. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β) [Fintype β]
  {i j : Fin n} {e : Fin m} {a b : Word m × β}

def SharedBound : Prop := ∀ {e : Fin m} {K L : G.Page},
  K ∈ P.T → L ∈ P.T → K ≠ L → e ∈ K.val → e ∈ L.val → P.gain K + P.gain L ≤ P.q e

theorem two_charges (pair : P.SharedBound) (h : G.Links e i j) (ht : P.Eligible e)
    (ha : P.Valid (slot i + slot j) a) (hb : P.Valid (slot i + slot j) b)
    (ae : a.1 e = false) (be : b.1 e = false)
    (disj : ∀ t, G.incidence i t = 1 → bit (a.1 t) + bit (b.1 t) ≤ 1) :
    P.pay a + P.pay b + 2 * P.w e ≤ 2 * P.opt 0 + P.q e := by
  rcases P.charge h ha ae with le | ⟨K,hK,ek,ka,la⟩
  · linarith [P.charge_eligible h ht hb be]
  rcases P.charge h hb be with le | ⟨L,hL,el,lb,lc⟩
  · linarith [P.charge_eligible h ht ha ae]
  have ne : K ≠ L := by
    rintro rfl
    obtain ⟨v,f,g,hf,hg,hval,af,_⟩ := h.at_put K (ha.1 K hK) ka
    have bf := lb f (by simp [hval])
    rw [put_of_ne (hf.apart h hg.ne.symm)] at bf
    specialize disj f (by simp [hf.incidence])
    norm_num [af,bf,bit] at disj
  linarith [pair hK hL ne ek el]

theorem rebate_nonneg (ex : P.Exchange) (pair : P.SharedBound) (h : G.Links e i j)
    (ht : P.Eligible e) : 0 ≤ P.rebate i j := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le {i})
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le {j})
  rcases ex.two (s := ∅) (i := i) (j := j) (by simp) (by simp) h.ne hx hy with
      ⟨a,b,ha,hb,hp,_⟩ | ⟨a,b,ha,hb,hp,abs,keep⟩
  · rw [del_empty] at hb
    change P.Valid (del {i,j}) a at ha
    unfold rebate z loss
    linarith [P.pay_le ha,P.pay_le hb]
  · have hi := P.deleted hx (i := i) (by simp [del])
    have hj := P.deleted hy (i := j) (by simp [del])
    have disj : ∀ t, G.incidence i t = 1 → bit (a.1 t) + bit (b.1 t) ≤ 1 := by
      intro t ht'
      rw [keep t i ht' (.inl (by simp [del]))]
      have hxt : x.1 t = false := by
        have hle : G.incidence i t * bit (x.1 t) ≤ G.degree x.1 i :=
          Finset.single_le_sum (f := fun u => G.incidence i u * bit (x.1 u))
            (fun u _ => mul_nonneg (by unfold incidence; split <;> norm_num)
              (by unfold bit; split <;> norm_num)) (Finset.mem_univ _)
        cases hxt : x.1 t
        · rfl
        · rw [ht', hxt, show bit true = 1 from rfl] at hle
          linarith
      cases hyt : y.1 t <;> simp [hxt, bit]
    rw [del_empty,zero_add] at ha hb
    obtain ⟨ae,be⟩ := abs e (h.absent hi) (h.symm.absent hj)
    have le := P.two_charges pair h ht ha hb ae be disj
    rw [P.q_eq h, loss] at le
    unfold rebate z loss
    linarith

theorem strong_free (ex : P.Exchange) (s : P.Slack) (h : G.Links e i j)
    (ht : P.Strong e) (hi : P.rho i j = P.z i) : P.z j ≤ P.w e := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le {i})
  obtain ⟨y,hy,py⟩ := s j
  have xi := P.deleted hx (i := i) (by simp [del])
  have xe := h.absent xi
  have eq : P.opt (slot i + slot j) = P.pay x := by
    unfold rho z loss at hi
    linarith
  have bound : ∀ a b, P.Valid (slot i + slot j) a → P.Valid 0 b →
      P.pay x + P.pay y ≤ P.pay a + P.pay b → a.1 e = true := by
    intro a b ha hb hp
    apply P.force_strong h ht ha
    linarith [P.pay_le ha, P.pay_le hb]
  have ye : y.1 e = true := by
    rw [del_single] at hx
    rcases ex.odd h.ne h.ne hx hy with
        ⟨a,b,ha,hb,hp,abs,_⟩ | ⟨a,b,ha,hb,hp,abs,_⟩ | ⟨a,b,ha,hb,hp,_⟩
    · have he := bound a b ha (P.feasible_down hb (slot_nonneg i)) hp
      cases he' : y.1 e
      · exact (Bool.false_ne_true ((abs e xe he').1.symm.trans he)).elim
      · rfl
    · have he := bound a b ha (P.feasible_down hb (slot_nonneg i)) hp
      cases he' : y.1 e
      · exact (Bool.false_ne_true ((abs e xe he').1.symm.trans he)).elim
      · rfl
    · have he := bound a b (P.valid_down ha (fun v => by
        simp only [Pi.add_apply]
        linarith [slot_nonneg i v])) hb hp
      have ha' := P.deleted ha (i := i) (by norm_num [slot,h.ne])
      exact (Bool.false_ne_true ((h.absent ha').symm.trans he)).elim
  obtain ⟨hv,hp⟩ := P.remove h hy ye
  have le := P.pay_le (P.valid_down hv (s := del {j}) (fun v => by
    rw [del_single]
    simp only [Pi.add_apply]
    linarith [slot_nonneg i v]))
  unfold z loss
  linarith

theorem outward_rebate (ex : P.Exchange) (s : P.Slack) (pair : P.SharedBound)
    (h : G.Links e i j) (ht : P.Strong e) (hi : P.rho i j = P.z i) :
    P.rebate i j = 0 := by
  have ge := P.rebate_nonneg ex pair h (P.strong_eligible ht)
  have he := P.rho_eq h (P.strong_eligible ht)
  have le := P.strong_free ex s h ht hi
  unfold rebate at *
  linarith

end TriangleFree.Forest.Model
