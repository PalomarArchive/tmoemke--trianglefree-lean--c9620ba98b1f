-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePanel
public import TriangleFree.CollectHub

@[expose] public section

/-! A selected ordinary edge exposes one unit at each of its ends and
is paid at exactly one of its two ports. Edges have separate labels,
including parallel slack edges in the doubled system. -/
namespace TriangleFree.Wiring
open Finset
open Forest.Tag
open scoped Classical
variable {n : ℕ} {ι : Type} [Fintype ι]

def edgeCell (w : ℚ) : Cell where
  width := 2
  S := twins
  F := fun X => w * bit (X 0)
  ex := by
    intro X hx Y hy i hi
    apply Exposure.exchange_two hx hy hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    change u ≠ v at hi
    simp [dist,hi]

theorem mem_edgeCell (w : ℚ) (X : Word 2) : X ∈ (edgeCell w).S ↔ X 0 = X 1 := by
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := mem_image.mp (show X ∈ twins from h)
    rfl
  · intro h
    change X ∈ twins
    refine mem_image.mpr ⟨X 0,mem_univ _,?_⟩
    funext j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rfl
    exact h

theorem edgeCell_score (w : ℚ) (X : Word 2) : (edgeCell w).F X = w * bit (X 0) := rfl

variable (s t : ι → Fin n) (w : ι → ℚ)

def edges : Panel n where
  I := ι
  cell := fun i => edgeCell (w i)
  mate := id
  inv := fun _ => rfl
  loc := fun i j => some (if j.val = 0 then s i else t i)
  free := fun _ _ _ _ => rfl

def edgeState (X : ι → Bool) : (edges s t w).State := fun i _ => X i

def edgeBits (A : (edges s t w).State) (i : ι) : Bool := A i (0 : Fin 2)

theorem edge_valid (X : ι → Bool) : (edges s t w).Valid (edgeState s t w X) :=
  ⟨fun i => (mem_edgeCell (w i) _).mpr rfl,fun _ => rfl⟩

theorem edge_score (X : ι → Bool) :
    (edges s t w).score (edgeState s t w X) = ∑ i, w i * bit (X i) := rfl

theorem edge_load (X : ι → Bool) (v : Fin n) :
    (edges s t w).load (edgeState s t w X) v = ∑ i,
      ((if s i = v then bit (X i) else 0) + (if t i = v then bit (X i) else 0)) := by
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin 2, if some (if j.val = 0 then s i else t i) = some v then bit (X i) else 0) = _
  simp [Fin.sum_univ_two]

theorem edge_decode {A : (edges s t w).State} (ha : (edges s t w).Valid A) :
    edgeState s t w (edgeBits s t w A) = A := by
  funext i j
  change A i (0 : Fin 2) = A i j
  change Fin 2 at j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rfl
  exact (mem_edgeCell (w i) _).mp (ha.1 i)

end TriangleFree.Wiring
