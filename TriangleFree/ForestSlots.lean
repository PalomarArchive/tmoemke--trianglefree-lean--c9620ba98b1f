-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageGain
public import TriangleFree.PageEdge

@[expose] public section

/-! Pair losses from the one-free-slot witnesses supplied by coverage. -/
namespace TriangleFree.Forest
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type}

theorem degree_nat (G : Graph n m) (X : Word m) (v : Fin n) :
    ∃ k : ℕ, G.degree X v = k := by
  refine ⟨∑ e, if X e then
      (if (G.edge e).1 = v ∨ (G.edge e).2 = v then 1 else 0 : ℕ) else 0, ?_⟩
  simp [degree, value, incidence, bit]

theorem free_slot {X : Word m} {i : Fin n} (h : G.degree X i < 2) :
    G.degree X i + 1 ≤ 2 := by
  obtain ⟨k,hk⟩ := degree_nat G X i
  rw [hk] at h ⊢
  have hn : k < 2 := by exact_mod_cast h
  exact_mod_cast hn

theorem pair_slots {i j : Fin n} {e : Fin m} (h : G.Links e i j) (v : Fin n) :
    G.incidence v e = (slot i + slot j) v := by
  rw [h.incidence]
  by_cases hv : v = i
  · simp [slot, hv, h.ne]
  · simp [slot, hv]

namespace Model
variable (P : Model G β) [Fintype β]

def Slack : Prop := ∀ j, ∃ y, P.Valid (slot j) y ∧ P.pay y = P.opt 0

theorem opt_down {r s : Vec n} (hr : ∀ i, r i ≤ 2) (hs : ∀ i, s i ≤ r i) :
    P.opt r ≤ P.opt s := by
  obtain ⟨x,hx,he⟩ := P.opt_exists _ hr
  rw [← he]
  exact P.pay_le (P.valid_down hx hs)

theorem rho_symm (i j : Fin n) : P.rho i j = P.rho j i := by
  simp only [rho, add_comm (slot i)]

theorem rho_self (i : Fin n) : P.rho i i = P.z i := by
  simp only [rho, z, loss, del_single]

theorem rho_nonneg (i j : Fin n) : 0 ≤ P.rho i j := by
  unfold rho
  exact sub_nonneg.mpr (P.opt_down (pair_le i j)
    (fun v => add_nonneg (slot_nonneg i v) (slot_nonneg j v)))

theorem rho_min (hex : P.Exchange) (hs : P.Slack) (i j k : Fin n) :
    min (P.rho i j) (P.rho j k) ≤ P.rho i k := by
  by_cases hij : i = j
  · subst i
    exact min_le_right _ _
  by_cases hkj : k = j
  · subst k
    exact min_le_left _ _
  obtain ⟨x,hx,he⟩ := P.opt_exists _ (pair_le i k)
  obtain ⟨y,hy,hf⟩ := hs j
  rw [P.rho_symm j k]
  unfold rho
  have one : ∀ {i a}, P.Valid (slot i) a → P.pay a ≤ P.opt 0 :=
    fun {i _} ha => P.pay_le (P.feasible_down ha (slot_nonneg i))
  rcases hex.odd hij hkj hx hy with ⟨a,b,ha,hb,hp,_⟩ | ⟨a,b,ha,hb,hp,_⟩ |
    ⟨a,b,ha,hb,hp,_⟩
  · apply le_trans (min_le_left _ _)
    linarith [P.pay_le ha, one hb]
  · apply le_trans (min_le_right _ _)
    linarith [P.pay_le ha, one hb]
  · apply le_trans (min_le_left _ _)
    have ht : P.Valid (slot i + slot j) a := P.valid_down ha fun v => by
      simp only [Pi.add_apply]
      linarith [slot_nonneg k v]
    linarith [P.pay_le ht, P.pay_le hb]

theorem rho_le (hex : P.Exchange) (hs : P.Slack) (i j : Fin n) : P.rho i j ≤ P.z i := by
  simpa only [P.rho_symm j i, min_self, P.rho_self] using P.rho_min hex hs i j i

omit [Fintype β] in
theorem deleted {r : Vec n} {x : Word m × β} (hx : P.Valid r x) {i : Fin n}
    (hi : r i = 2) : G.degree x.1 i ≤ 0 := by
  linarith [hx.2 i, P.O.nonneg x.2 i]

omit [Fintype β] in
theorem remove {i j : Fin n} {e : Fin m} (h : G.Links e i j) {r : Vec n} {x : Word m × β}
    (hx : P.Valid r x) (he : x.1 e = true) :
    P.Valid (r + (slot i + slot j)) (put x.1 e false,x.2) ∧
    P.pay (put x.1 e false,x.2) = P.pay x - P.w e := by
  refine ⟨⟨hx.1.remove e, fun v => ?_⟩, ?_⟩
  · simp [degree_put, he, bit, pair_slots h]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hx.2 v
  · simp [pay, value_put, he, bit]
    ring

theorem q_eq {i j : Fin n} {e : Fin m} (h : G.Links e i j) :
    P.q e = 2 * P.w e - P.loss {i,j} := by
  rcases h with h | h <;> simp [q, h, Finset.pair_comm]

end Model

theorem slack_of_covered {w : Vec m} {M : Word m} {T : Finset G.Page}
    (hc : G.Covered M w)
    (ht : ∀ X ∈ ties G.family M w, (Model.mk (vacuous n) T w).Valid 0 (X,()) ∧
        (Model.mk (vacuous n) T w).pay (X,()) = (Model.mk (vacuous n) T w).opt 0) :
    (Model.mk (vacuous n) T w).Slack := by
  intro i
  obtain ⟨X,hX,hdeg⟩ := hc.2 i
  obtain ⟨hvalid,he⟩ := ht X hX
  refine ⟨(X,()), ⟨hvalid.1, fun j => ?_⟩, he⟩
  by_cases hj : j = i
  · subst j
    simpa [vacuous, slot] using free_slot hdeg
  · simpa [slot, hj] using hvalid.2 j

end TriangleFree.Forest
