-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireEdge
public import TriangleFree.WireSepTile

@[expose] public section

namespace TriangleFree.Wiring
open Finset
variable {n m : ℕ} (G : Graph n m) (w : Vec m) (e : Fin m)

def edgeEnd (j : Fin 2) : Fin n :=
  if j.val = 0 then (G.edge e).1 else (G.edge e).2

theorem edgeEnd_load (X : Word 2) (same : X 0 = X 1) (i : Fin n) :
    (∑ j, if edgeEnd G e j = i then bit (X j) else 0) = G.incidence i e * bit (X 0) := by
  simp only [Fin.sum_univ_two,edgeEnd,Graph.incidence]
  have ne := (G.ordered e).ne
  by_cases h : (G.edge e).1 = i
  · subst i
    simp [ne.symm]
  simp [h,← same]

def edgeTile : Tile G w {e} (fun _ => True) where
  cell := edgeCell (w e)
  loc := edgeEnd G e
  valid := fun _ _ _ _ => trivial
  read X _ := by
    refine ⟨fun _ => X e,(mem_edgeCell _ _).mpr rfl,?_,?_⟩
    · intro i
      rw [sum_singleton]
      exact edgeEnd_load G e (fun _ => X e) rfl i
    · rw [sum_singleton]
      rfl
  write A h := by
    refine ⟨fun _ => A (0 : Fin 2),trivial,?_,?_⟩
    · intro i
      rw [sum_singleton]
      exact edgeEnd_load G e A ((mem_edgeCell _ _).mp h) i
    · rw [sum_singleton]
      rfl

end TriangleFree.Wiring
