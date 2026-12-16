-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestRouteInsert

@[expose] public section

/-! A lower bound from inserting an entire path and an upper recurrence
from one exchange at the endpoints. No reverse exchange is required. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v : Fin n} {U : Finset (Fin n)} {W B L : ℚ}

theorem Route.lower (p : P.Route i k U W B L) :
    P.rho i k + W ≤ P.loss U := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le U)
  have hi := P.deleted hx (i := i) (by simp [del,p.first])
  obtain ⟨y,hy,py⟩ := p.insert_path (r := slot i + slot k) hx
    (fun a => add_nonneg (slot_nonneg i a) (slot_nonneg k a)) (add_comm _ _)
    (fun _ h => h.absent hi) (fun _ _ _ _ h _ ht _ => Bool.false_ne_true
      ((h.absent hi).symm.trans ht))
  unfold rho loss
  linarith [P.pay_le hy]

theorem Route.eq_of_upper (p : P.Route i k U W B L) (l : P.Laws)
    (hu : P.loss U ≤ (∑ v ∈ U, P.z v) - B) :
    P.loss U = (∑ v ∈ U, P.z v) - B ∧ P.rho i k = P.loss U - W ∧ P.rho i k = L := by
  have ha := p.short l
  have hb := p.lower
  have hc := (p.price_le l).1
  constructor
  · linarith
  constructor <;> linarith

theorem Route.exchange_bound (p : P.Route i k (insert i (insert k U)) W B L)
    (ex : P.Exchange) (hi : i ∉ U) (hk : k ∉ U) (ne : i ≠ k) (hu : U.Nonempty)
    (gap : P.loss (insert i U) + P.loss (insert k U) < 2 * W) :
    P.loss (insert i (insert k U)) + P.loss U ≤ P.loss (insert i U) + P.loss (insert k U) := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le (insert i U))
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le (insert k U))
  rcases ex.two hi hk ne hx hy with ⟨a,b,ha,hb,hp,_⟩ | ⟨a,b,ha,hb,hp,abs,_⟩
  · unfold loss
    linarith [P.pay_le ha, P.pay_le hb]
  · have xi := P.deleted hx (i := i) (by simp [del])
    have yk := P.deleted hy (i := k) (by simp [del])
    have miss (t : Fin m) (h : G.Links t i k) := abs t (h.absent xi) (h.symm.absent yk)
    have eq : 0 + del (insert i (insert k U)) = (del U + slot i + slot k) + (slot i + slot k) := by
      rw [del_insert_slot (by simp [hi,ne]),del_insert_slot hk,zero_add]
      ac_rfl
    have neq : insert i (insert k U) ≠ ({i,k} : Finset (Fin n)) := by
      obtain ⟨v,hv⟩ := hu
      intro heq
      have mem : v ∈ ({i,k} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem hv)
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl
      · exact hi hv
      · exact hk hv
    obtain ⟨a',ha',pa⟩ := p.insert_path (r := 0) ha (fun _ => le_rfl) eq (fun t h => (miss t h).1)
      (fun he => (neq he).elim)
    obtain ⟨b',hb',pb⟩ := p.insert_path (r := 0) hb (fun _ => le_rfl) eq (fun t h => (miss t h).2)
      (fun he => (neq he).elim)
    unfold loss at gap
    linarith [P.pay_le ha', P.pay_le hb']

end TriangleFree.Forest.Model
