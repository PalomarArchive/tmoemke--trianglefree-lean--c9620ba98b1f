-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReserveCasesBase

@[expose] public section

/-! A single count-exchange theorem supplies both the path argument and
the virtual-price exchanges. The odd case starts from the single label,
so the only possible partners are the opposite pair or the dummy. -/
namespace TriangleFree.Forest
variable {n m : ℕ} {G : Graph n m} {β : Type}
  {i j k : Fin n} {x y : Word m × β} {r s : Vec n}

theorem slot_natural (i v : Fin n) : ∃ t : ℕ, slot i v = t := by
  by_cases hv : v = i
  · exact ⟨1,by simp [slot,hv]⟩
  · exact ⟨0,by simp [slot,hv]⟩

theorem Pairable.natural (h : Pairable r) (v : Fin n) : ∃ t : ℕ, r v = t := by
  induction h with
  | empty => exact ⟨0,by simp⟩
  | more _ i j ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := slot_natural i v
    obtain ⟨c,hc⟩ := slot_natural j v
    exact ⟨a+(b+c),by simp [ha,hb,hc]⟩

namespace Model
variable {P : Model G β} {a b : Vec n}

theorem Output.swap_in (h : P.Output x y r s a b) : P.Output y x s r a b := by
  obtain ⟨u,v,hu,hv,le,zero,keep⟩ := h
  exact ⟨u,v,hu,hv,(add_comm _ _).trans_le le,fun e f g => zero e g f,
    fun e i hit full => (keep e i hit full.symm).trans (add_comm _ _)⟩

theorem Output.swap_out (h : P.Output x y r s a b) : P.Output x y r s b a := by
  obtain ⟨u,v,hu,hv,le,zero,keep⟩ := h
  exact ⟨v,u,hv,hu,le.trans_eq (add_comm _ _),fun e f g => (zero e f g).symm,
    fun e i hit full => (add_comm _ _).trans (keep e i hit full)⟩

theorem Jump.evenExchange (h : P.Jump) : P.EvenExchange := by
  intro i r s x y hr hs lt hx hy
  rcases h hr.natural hs.natural lt hx hy with t | t | t | t
  · exact .inl t
  · exact .inr (.inl t)
  · exact .inr (.inr t)
  · exact (t.1 ⟨hr,hs⟩).elim

theorem Jump.two (h : P.Jump) {U : Finset (Fin n)} (hi : i ∉ U) (hj : j ∉ U) (ne : i ≠ j)
    (hx : P.Valid (del (insert i U)) x) (hy : P.Valid (del (insert j U)) y) :
    P.Output x y (del (insert i U)) (del (insert j U)) (del (insert i (insert j U))) (del U) ∨
    P.Output x y (del (insert i U)) (del (insert j U))
      (del U + slot i + slot j) (del U + slot i + slot j) := by
  rcases h.evenExchange (i := i) (pairable_del _) (pairable_del _)
      (by norm_num [del,ne,hi]) hx hy with ⟨_,out⟩ | ⟨k,hk,lt,_⟩ | ⟨k,lt,out⟩
  · left
    rw [del_insert_slot hi,add_sub_cancel_right] at out
    rw [del_insert_slot hi,del_insert_slot (show i ∉ insert j U by simp [ne,hi])]
    exact out.swap_out
  · by_cases eq : k = j
    · subst k
      norm_num [del,hk,hj] at lt
    · simp [del,hk,eq] at lt
  · have eq : k = j := by
      by_contra hn
      by_cases hk : k = i
      · subst k
        norm_num [del,ne,hi] at lt
      · simp [del,hk,hn] at lt
    subst k
    right
    rw [del_insert_slot hi,del_insert_slot hj] at out ⊢
    convert out using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)

theorem Jump.odd (h : P.Jump) (hi : i ≠ j) (hk : k ≠ j)
    (hx : P.Valid (slot i + slot k) x) (hy : P.Valid (slot j) y) :
    P.Output x y (slot i + slot k) (slot j) (slot i + slot j) (slot k) ∨
    P.Output x y (slot i + slot k) (slot j) (slot k + slot j) (slot i) ∨
    P.Output x y (slot i + slot k) (slot j) (slot i + slot k + slot j) 0 := by
  rcases h (i := j) (slot_natural j) (pairable_pair i k).natural
      (by norm_num [slot,hi.symm,hk.symm]) hy hx with
    ⟨le,_⟩ | ⟨v,ne,lt,_⟩ | ⟨v,lt,out⟩ | ⟨_,out⟩
  · norm_num [slot,hi.symm,hk.symm] at le
  · rw [show slot j v = 0 by simp [slot,ne]] at lt
    exact (add_nonneg (slot_nonneg i v) (slot_nonneg k v)).not_gt lt |>.elim
  · have cases : v = i ∨ v = k := by
      by_contra! hne
      simp [slot,hne.1,hne.2] at lt
      exact (slot_nonneg j v).not_gt lt
    rcases cases with rfl | rfl
    · right; left
      convert out.swap_in.swap_out using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
    · left
      convert out.swap_in.swap_out using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
  · rw [sub_self] at out
    exact .inr (.inr out.swap_in.swap_out)

theorem Jump.exchange (h : P.Jump) : P.Exchange :=
  ⟨fun hi hj ne hx hy => h.two hi hj ne hx hy, fun hi hk hx hy => h.odd hi hk hx hy⟩

end Model
end TriangleFree.Forest
