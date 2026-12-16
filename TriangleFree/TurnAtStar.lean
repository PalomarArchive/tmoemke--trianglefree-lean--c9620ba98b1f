-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnSign

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}
namespace TurnRule
variable (R : G.TurnRule M)

def request (x : Transcript n m) (v : Fin n) (b : Bool) (p q : Fin (m+2)) : Prop :=
  b = false ∧ ∃ K ∈ G.views M x v, ∃ i j, p = Fin.castAdd 2 i ∧ q = Fin.castAdd 2 j ∧
    R.pair K v i j

theorem disjoint (x : Transcript n m) (v : Fin n) (b : Bool) :
    Prescription (R.request x v b) := by
  constructor
  · rintro p q ⟨hb,K,hK,i,j,rfl,rfl,h⟩
    exact ⟨hb,K,hK,j,i,rfl,rfl,(R.pairs K v).swap h⟩
  · rintro p q ⟨_,K,_,i,j,rfl,rfl,h⟩ eq
    exact (R.pairs K v).free h (Fin.castAdd_injective _ _ eq)
  · rintro p q r ⟨_,K,hK,i,j,rfl,rfl,h⟩ ⟨_,L,hL,i',j',e,rfl,h'⟩
    have same := Fin.castAdd_injective _ _ e
    subst i'
    have key := G.views_unique hK hL (R.valid K v i j h).1 (R.valid L v i j' h').1
    subst L
    exact congrArg (Fin.castAdd 2) ((R.pairs K v).unique h h')

variable (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V)

include c ok hv in
theorem compatible (b : Bool) (p q : Fin (m+2)) (h : R.request x v b p q) :
    let X := G.slots (G.double M) b v
    let Y := starSlots (answer x v) b
    X p ≠ Y p ∧ X q = Y p ∧ Y q = X p ∧ R.signs x v b q = -R.signs x v b p := by
  obtain ⟨rfl,K,hK,i,j,rfl,rfl,forced⟩ := h
  obtain ⟨ei,a,ne,left⟩ := R.valid _ _ _ _ forced
  obtain ⟨ej,b,_,right⟩ := R.valid _ _ _ _ ((R.pairs K v).swap forced)
  rw [G.view_report c.legal hK ei] at ne left
  rw [G.view_report c.legal hK ej] at right
  dsimp only
  simp only [G.star_old,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
    a,b,↓reduceIte,R.signs_first,R.on_view hK ei,R.on_view hK ej]
  exact ⟨ne,left,right.symm,(R.directed (c.orientable ok hv hK)).keeps _ _ _ forced⟩

include c ok hv in
theorem size (b : Bool) (p : Fin (m+2)) :
    let X := G.slots (G.double M) b v
    let Y := starSlots (answer x v) b
    (X p ≠ Y p → R.signs x v b p = 1 ∨ R.signs x v b p = -1) ∧
    (X p = Y p → R.signs x v b p = 0) := by
  have ha := answer_mem (c.queried hv)
  have old (a : Bool) (q : Fin (m+2)) :=
    And.intro (c.screens.signed.active _ _ ha a q) (c.screens.signed.off _ _ ha a q)
  cases b with
  | true => exact old true p
  | false =>
    refine Fin.addCases (fun i => ?_) (fun t => ?_) p
    · dsimp only
      rw [R.signs_first]
      by_cases h : ∃ K ∈ G.views M x v, i ∈ K.1
      · obtain ⟨K,hK,hi⟩ := h
        have eq := G.star_changed (c.coherence ok) c.legal ha M i
        have odd := G.multAt_odd M (reported K.2) K.1 i v
        rw [G.view_report c.legal hK hi,and_iff_right hi,← eq] at odd
        rw [R.on_view hK hi]
        have dir := R.directed (c.orientable ok hv hK)
        exact ⟨fun ne => dir.active _ _ (odd.mpr ne),
          fun e => dir.off _ _ (fun h => (odd.mp h) e)⟩
      rw [R.singleton h]
      exact old false _
    dsimp only
    rw [R.signs_slack]
    exact old false _

end TurnRule
end TriangleFree.Graph
