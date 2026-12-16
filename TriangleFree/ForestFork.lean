-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestInsert
public import TriangleFree.PagePath

@[expose] public section

/-! A local proof of the mark constraint. Exchange at the two ends of
a two-edge path cannot introduce a chord absent from both inputs. Thus
the one-sided bound on the loss of the three vertices needs no estimate
on the gain of that triangle. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β)
  {i j k : Fin n} {e f : Fin m} {a : Word m × β}

theorem insert_fork (h : G.Links e i j) (g : G.Links f j k) (ne : i ≠ k)
    (ha : P.Valid (del {j} + slot i + slot k) a)
    (abs : ∀ t, G.Links t i k → a.1 t = false) :
    ∃ b, P.Valid 0 b ∧ P.pay b = P.pay a + P.w e + P.w f := by
  have hj := P.deleted ha (i := j) (by simp [del, slot, h.ne.symm, g.ne])
  have eq : del {j} + slot i + slot k = 0 + (slot j + slot k) + (slot j + slot i) := by
    rw [del_single, zero_add]
    ac_rfl
  rw [eq] at ha
  obtain ⟨hb,pb⟩ := P.place h.symm ha (h.symm.absent hj) (ha.1.put_free h.symm hj)
  have st := Only.starts hj h.symm
  have safe : G.Avoids P.T (put (put a.1 e true) f true) := by
    apply hb.1.put_safe g
    intro v t u ht hu xt xu
    obtain rfl := st _ _ ht xt
    have hne := hu.symm.apart h g.ne.symm
    change put a.1 e true u = true at xu
    rw [put_of_ne hne, abs u hu.symm] at xu
    cases xu
  obtain ⟨hc,pc⟩ := P.place g hb (st.absent g ne.symm) safe
  exact ⟨_,hc,by rw [pc,pb]⟩

theorem fork_deleted (h : G.Links e i j) (g : G.Links f j k) (ne : i ≠ k)
    (ha : P.Valid (del {i,k,j}) a) :
    ∃ b, P.Valid (slot i + slot k) b ∧ P.pay b = P.pay a + P.w e + P.w f := by
  have hj := P.deleted ha (i := j) (by simp [del])
  have hk := P.deleted ha (i := k) (by simp [del])
  have eq : del {i,k,j} = (slot i + slot k) + (slot k + slot j) + (slot j + slot i) := by
    rw [del_insert_slot (by simp [ne,h.ne]), del_insert_slot (by simpa using g.ne.symm),del_single]
    ac_rfl
  rw [eq] at ha
  obtain ⟨hb,pb⟩ := P.place h.symm ha (h.symm.absent hj) (ha.1.put_free h.symm hj)
  have free : G.degree (put a.1 e true) k ≤ 0 := by
    rw [h.degree_away _ ne.symm g.ne.symm]; exact hk
  obtain ⟨hc,pc⟩ := P.place g.symm hb (g.symm.absent free) (hb.1.put_free g.symm free)
  exact ⟨_,hc,by rw [pc,pb]⟩

variable [Fintype β]

theorem fork_loss (ex : P.Exchange) (h : G.Links e i j) (g : G.Links f j k) (ne : i ≠ k)
    (he : 0 < P.q e) (hf : 0 < P.q f) :
    P.loss {i,k,j} + P.z j ≤ P.loss {i,j} + P.loss {k,j} := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le {i,j})
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le {k,j})
  have hi := P.deleted hx (i := i) (by simp [del])
  have hk := P.deleted hy (i := k) (by simp [del])
  rcases ex.two (s := {j}) (i := i) (j := k) (by simpa using h.ne)
      (by simpa using g.ne.symm) ne hx hy with ⟨a,b,ha,hb,hp,_⟩ | ⟨a,b,ha,hb,hp,abs,_⟩
  · unfold z loss
    linarith [P.pay_le ha, P.pay_le hb]
  · have nt (t : Fin m) (ht : G.Links t i k) := abs t (ht.absent hi) (ht.symm.absent hk)
    obtain ⟨a',ha',pa⟩ := P.insert_fork h g ne ha fun t ht => (nt t ht).1
    obtain ⟨b',hb',pb⟩ := P.insert_fork h g ne hb fun t ht => (nt t ht).2
    rw [P.q_eq h, loss] at he
    rw [P.q_eq g.symm, loss] at hf
    linarith [P.pay_le ha', P.pay_le hb']

theorem fork_price (ex : P.Exchange) (h : G.Links e i j) (g : G.Links f j k) (ne : i ≠ k)
    (he : P.Eligible e) (hf : P.Eligible f) :
    P.rho i k ≤ P.rho i j + P.rho k j - P.z j := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le {i,k,j})
  obtain ⟨y,hy,py⟩ := P.fork_deleted h g ne hx
  have hl := P.fork_loss ex h g ne he.1 hf.1
  rw [P.rho_eq h he, P.rho_eq g.symm hf]
  unfold loss at hl
  unfold loss rho
  linarith [P.pay_le hy]

theorem single_mark (ex : P.Exchange) (s : P.Slack)
    (h : G.Links e i j) (g : G.Links f k j) (he : P.Eligible e) (hf : P.Eligible f)
    (hi : P.rho i j < P.z j) (hk : P.rho k j < P.z j) : i = k := by
  by_contra ne
  have hl := P.fork_price ex h g.symm ne he hf
  have hr := P.rho_min ex s i j k
  rw [P.rho_symm j k] at hr
  rcases min_choice (P.rho i j) (P.rho k j) with ht | ht <;> rw [ht] at hr <;> linarith

end TriangleFree.Forest.Model
