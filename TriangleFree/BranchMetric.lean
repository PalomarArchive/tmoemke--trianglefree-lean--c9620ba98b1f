-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchBase

@[expose] public section

/-! Pair losses at a leaf. The path identity gives the shift through
the parent. The triangle inequality for reservations then pays for
a detour through an exterior leaf, including repeated terminals. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}

theorem Tip.shift (a : P.Tip U i p e) (l : P.Laws) (tree : P.Tree U)
    (hj : j ∈ U) (ne : i ≠ j) : P.rho i j = P.fee i p + P.rho p j - P.w e := by
  obtain ⟨V,sub,W,B,L,r⟩ := tree i a.mem j hj
  cases r with
  | point => exact (ne rfl).elim
  | @step i u j V W B L d h t out tail =>
    have up := a.only u (sub (mem_insert_of_mem tail.first)) ⟨d,h,t⟩
    subst u
    have ed := h.unique a.link
    subst d
    obtain ⟨cost,rho,_⟩ := (Route.step h t out tail).exact_loss l
    obtain ⟨cost',rho',_⟩ := tail.exact_loss l
    rw [sum_insert out] at cost
    unfold fee
    linarith

theorem Tip.cost (a : P.Tip U i p e) :
    P.q e = 2 * P.w e - P.fee i p - P.z p := by
  rw [P.q_eq a.link,fee,rebate]
  ring

theorem Tip.detour (a : P.Tip U k p e) (l : P.Laws) (tree : P.Tree U)
    (hi : i ∈ U) (hj : j ∈ U) (ki : k ≠ i) (kj : k ≠ j) :
    P.rho i k + P.rho j k + P.q e ≤ P.fee k p + P.rho i j := by
  rw [P.rho_symm i k,P.rho_symm j k,a.shift l tree hi ki,a.shift l tree hj kj,a.cost]
  have low := P.rho_min l.exchange l.slack i p j
  rw [P.rho_symm i p] at low
  rcases min_choice (P.rho p i) (P.rho p j) with h|h
  · linarith [P.rho_le l.exchange l.slack p j]
  · linarith [P.rho_le l.exchange l.slack p i]

theorem Tip.gap (a : P.Tip U i p e) (b : P.Tip U j q f) (l : P.Laws)
    (tree : P.Tree U) (ne : i ≠ j) (pj : p ≠ j) :
    2 * P.rho i j + P.q e + P.q f ≤ P.fee i p + P.fee j q := by
  rw [a.shift l tree b.mem ne,P.rho_symm p j,b.shift l tree a.parent pj.symm,a.cost,b.cost]
  linarith [P.rho_le l.exchange l.slack q p,P.rho_le l.exchange l.slack p q,P.rho_symm p q]

end TriangleFree.Forest.Model
