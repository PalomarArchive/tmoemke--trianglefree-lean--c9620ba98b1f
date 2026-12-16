-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeTransfer

@[expose] public section

/-! Move the fixed charge of each selected chord to its chosen book,
once in each color. In particular a common chord changing its chosen
book still contributes both transfers. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {M X Y : Word m}
    {r t t' : G.Page → Fin m} {a b : Fin n} {own : Fin m → Fin n}

noncomputable def reassigned (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (X : Word m) (t : G.Page → Fin m) : P.BookIndex T → ℚ
  | .inl e => P.oldSpokes T own X e.val -
      P.budget a b e.val / 2 * (((P.routed T X e.val).card : ℚ) - bit (X e.val)) +
      ∑ K ∈ P.charged T X t e.val, P.pagePrice a b K
  | .inr i => P.hubLinear T own i.val X

noncomputable def rerouteCharge (P : Model G β) (T : Finset (Fin n)) (a b : Fin n)
    (X : Word m) (t : G.Page → Fin m) : P.BookIndex T → P.BookIndex T → ℚ
  | .inl e, .inl f => P.chordFlow T X (P.anchor T) t (P.pagePrice a b) e.val f.val
  | _, _ => 0

def SharedCharges (P : Model G β) (T : Finset (Fin n)) (X Y : Word m)
    (t t' : G.Page → Fin m) : P.BookIndex T → P.BookIndex T → Prop
  | .inl e, .inl f => P.PairAgree T X Y (P.anchor T) t (P.anchor T) t' e.val f.val
  | _, _ => True

theorem rerouteCharge_reverse (a b : Fin n) (ht : P.Partners T X t) (ht' : P.Partners T Y t')
    {v u : P.BookIndex T} (h : P.SharedCharges T X Y t t' v u) :
    P.rerouteCharge T a b X t v u = -P.rerouteCharge T a b Y t' u v := by
  rcases v with e|i <;> rcases u with f|j
  · exact chordFlow_reverse _ (P.anchor_partners T X) ht (P.anchor_partners T Y) ht' h
  all_goals simp [rerouteCharge]

theorem rerouteCharge_total (own : Fin m → Fin n) (a b : Fin n)
    (ht : P.Partners T X t) (v : P.BookIndex T) :
    P.pieceLinear T own a b v X + (∑ u, P.rerouteCharge T a b X t v u) =
      P.reassigned T own a b X t v := by
  rw [Fintype.sum_sum_type]
  rcases v with e|i
  · have flow := chordFlow_total (P.pagePrice a b) e.val (P.anchor_partners T X) ht
    rw [← sum_attach (P.treeEdges T)] at flow
    simp only [pieceLinear,bookLinear,rerouteCharge,reassigned,sum_const_zero,add_zero]
    rw [show (∑ f : ↥(P.treeEdges T), P.chordFlow T X (P.anchor T) t (P.pagePrice a b) e.val f.val)
      = _ from flow]
    ring
  simp [pieceLinear,rerouteCharge,reassigned]

noncomputable def reassign (P : Model G β) (T : Finset (Fin n)) (a b : Fin n)
    (M X : Word m) (r t : G.Page → Fin m) (v u : P.BookIndex T) : ℚ :=
  P.rerouteCharge T a b X t v u - P.rerouteCharge T a b M r v u

theorem reassign_reverse (a b : Fin n) (hr : P.Partners T M r)
    (ht : P.Partners T X t) (ht' : P.Partners T Y t') {v u : P.BookIndex T}
    (h : P.SharedCharges T X Y t t' v u) :
    P.reassign T a b M X r t v u = -P.reassign T a b M Y r t' u v := by
  have ref : P.SharedCharges T M M r r v u := by
    rcases v with e|i <;> rcases u with f|j
    · exact fun _ _ _ => ⟨Iff.rfl,fun _ => ⟨rfl,rfl⟩⟩
    all_goals trivial
  rw [reassign,reassign,rerouteCharge_reverse a b ht ht' h,rerouteCharge_reverse a b hr hr ref]
  ring

theorem reassign_delta (own : Fin m → Fin n) (a b : Fin n) (l : P.Laws)
    (hr : P.Partners T M r) (ht : P.Partners T X t) (v : P.BookIndex T) :
    (∑ e, P.removedCoeff T own a b v e * (bit (X e) - bit (M e))) +
      (∑ u, P.reassign T a b M X r t v u) =
      P.reassigned T own a b X t v - P.reassigned T own a b M r v := by
  rw [P.removedCoeff_delta T own a b l,← rerouteCharge_total own a b ht,
    ← rerouteCharge_total own a b hr]
  simp only [reassign,sum_sub_distrib]
  ring

end TriangleFree.Forest.Model
