-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Transition
public import TriangleFree.Witness

@[expose] public section

/-!
The contraction does not require the search to provide a simple trace.
A return to the opposite end of the selected faulty wire suffices.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {a : Port n m ⊕ Port n m}

theorem contract_return (pos : X.Positive)
    (bad : X.bits a ≠ X.bits (X.L.mate a))
    (others : ∀ p : Port n m, X.L.marked p → (.inl p : Port n m ⊕ Port n m) ≠ a →
      .inl p ≠ X.L.mate a → X.A p.1 p.2 = X.c p)
    (leg : Leg X.L.mate (fun z => X.bits z = X.bits (X.L.mate z)) X.turn a (X.L.mate a) k) :
    ∃ (j : ℕ) (T : X.L.Round j) (h : 0 < j), T.C.left ⟨0,h⟩ = a ∧
      ∀ r ∈ T.fresh, ∃ Y, X.Step T Y r ∧ Y.Fresh := by
  obtain ⟨C⟩ := closed_cycle X.L.mate_inv
    (X.L.turn_symm X.bits (fun _ _ => Link.symm))
    (X.L.turn_ne X.bits (fun _ _ => Link.ne)) X.generic bad leg
  obtain ⟨T,eq⟩ := C.round
  have first : T.C.left ⟨0,C.positive⟩ = a := by rw [eq,C.first]
  have ok : T.Allowed X.A X.c X.S X.current := by
    refine ⟨C.positive,?_,?_,?_⟩
    · intro i
      rw [eq]
      exact C.last i
    · intro i
      rw [eq]
      exact C.turns i
    intro g hg p hp away
    refine others p ⟨g,hg,hp⟩ ?_ ?_
    · exact fun e => (away _).1 (e.trans first.symm)
    intro e
    have free := (T.off_mate (.inl p)).mpr away
    rw [e,X.L.mate_inv] at free
    exact (free _).1 first.symm
  refine ⟨C.k,T,C.positive,first,fun r hr => ?_⟩
  obtain ⟨Y,step⟩ := X.contract T ok r hr
  exact ⟨Y,step,step.fresh pos⟩

end TriangleFree.Search.Position
