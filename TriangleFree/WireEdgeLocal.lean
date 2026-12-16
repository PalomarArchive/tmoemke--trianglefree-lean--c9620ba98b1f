-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireEdge
public import TriangleFree.WireCompilePlan

@[expose] public section

/-! The two ports of a twin cell have equal occupation. Either port
alone suffices to value its change, and an unpriced cell requires no
visible port for its local payment. -/
namespace TriangleFree.Wiring
open Finset Graph
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}

theorem edge_flip {C : Cell} {p : ℚ} (edge : C = edgeCell p)
    {A : Word C.width} (ha : A ∈ C.S) (i j : Fin C.width) (ne : i ≠ j) :
    flip A i j ∈ C.S := by
  subst C
  change Word 2 at A
  have eq := (mem_edgeCell p _).mp ha
  apply (mem_edgeCell p _).mpr
  change Fin 2 at i j
  change flip A i j 0 = flip A i j 1
  have a : (0 : Fin 2) = i ∨ (0 : Fin 2) = j := by omega
  have b : (1 : Fin 2) = i ∨ (1 : Fin 2) = j := by omega
  simp only [flip,a,b,↓reduceIte,eq]

theorem edge_value {C : Cell} {p : ℚ} (edge : C = edgeCell p) (j : Fin C.width)
    (A : Word C.width) (ha : A ∈ C.S) : C.F A = p * bit (A j) := by
  subst C
  change Word 2 at A
  have eq := (mem_edgeCell p _).mp ha
  change Fin 2 at j
  rw [edgeCell_score]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rfl
  rw [eq]

namespace Panel.Charts
variable (D : P.Charts G M w) {X : P.State} {v : P.I}

/-- A payment at an ordinary edge may use either endpoint. -/
theorem edge_local {p : ℚ} (edge : P.cell v = edgeCell p)
    (hx : X v ∈ (P.cell v).S) (j : Fin (P.cell v).width)
    (seen : p ≠ 0 → D.see v ⟨v,j⟩)
    (pay : ∀ x, D.Valid v x →
      D.credit v x ≤ p * sign (X v) j * |D.signal v x ⟨v,j⟩|) : D.Local X v := by
  refine .affine (fun i => if i = j then p else 0) 0
    (fun i l ne _ _ => edge_flip edge hx i l ne) ?_ ?_ ?_
  · intro Y hy
    rw [edge_value edge j Y hy]
    simp [value]
  · intro i hi
    by_cases h : i = j
    · subst i
      exact seen (by simpa using hi)
    exact (hi (ite_eq_right h)).elim
  intro x h
  simpa only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte] using pay x h

/-- At the original coefficient the full edge credit follows from
the absolute signal at one endpoint, for either sign of the weight. -/
theorem original_local (e : Fin m) (edge : P.cell v = edgeCell (w e))
    (hx : X v ∈ (P.cell v).S) (j : Fin (P.cell v).width) (ref : X v j = M e)
    (seen : D.see v ⟨v,j⟩)
    (size : ∀ x, D.Valid v x → |D.signal v x ⟨v,j⟩| = |diff M (reported x) e|)
    (pay : ∀ x, D.Valid v x → D.credit v x ≤ w e * diff M (reported x) e) : D.Local X v := by
  refine D.edge_local edge hx j (fun _ => seen) (fun x h => (pay x h).trans ?_)
  rw [size x h,mul_assoc]
  apply le_of_eq
  congr 1
  unfold diff sign bit
  rw [ref]
  cases M e <;> cases reported x e <;> norm_num

theorem unpriced_local (edge : P.cell v = edgeCell 0) (hx : X v ∈ (P.cell v).S)
    (pay : ∀ x, D.Valid v x → D.credit v x ≤ 0) : D.Local X v := by
  have zero : 0 < (P.cell v).width := by rw [edge]; exact Nat.zero_lt_succ _
  refine D.edge_local edge hx ⟨0,zero⟩ (fun h => (h rfl).elim) ?_
  intro x h
  simpa only [zero_mul] using pay x h

end Panel.Charts
end TriangleFree.Wiring
