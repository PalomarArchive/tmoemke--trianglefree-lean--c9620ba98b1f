-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftTurns
public import TriangleFree.ShiftFacesBase
public import TriangleFree.TurnBase
public import TriangleFree.ShiftDenseBase

@[expose] public section

/-! Transfer a local turn plan to numbered edge incidences. Simplicity
of the graph identifies both the neighbor and the edge uniquely. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical

variable {n m : ℕ} (G : Graph n m) {X Y : Word m} {A : Finset (Fin n)}
    {F : Turn.Family (Fin n)} {r : Turn.Plan (Fin n)}

def edgeTurns (r : Turn.Plan (Fin n)) (x : Fin n) (e f : Fin m) : Prop :=
  ∃ y z, G.Links e x y ∧ G.Links f x z ∧ r x y z

theorem edgeTurns_pairs (use : Turn.Uses (G.paint X) F r) (x : Fin n) :
    Signs.Prescription (G.edgeTurns r x) := by
  constructor
  · rintro e f ⟨y,z,ey,fz,t⟩
    exact ⟨z,y,fz,ey,(use.pairs x).swap t⟩
  · rintro e f ⟨y,z,ey,fz,t⟩
    exact ey.apart fz ((use.pairs x).free t)
  · rintro e f g ⟨y,z,ey,fz,t⟩ ⟨u,v,eu,gv,s⟩
    have := ey.right_eq eu
    subst u
    have := (use.pairs x).unique t s
    subst v
    exact fz.unique gv

theorem area_link {e : Fin m} {x y : Fin n} {B : Finset (Fin n)}
    (reach : Reach (G.unionAdj X Y) A B) (h : G.Links e x y)
    (hx : x ∈ B) (hy : y ∈ B) : e ∈ G.area X Y A := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have ne := h.ne
  rcases h with h | h <;> rw [h]
  · exact ⟨ne,B,reach,hx,hy⟩
  · exact ⟨ne.symm,B,reach,hy,hx⟩

theorem turn_guard
    (inside : ∀ B ∈ F, Reach (G.unionAdj X Y) A B)
    (use : Turn.Uses (G.paint X) F r)
    (anti : ∀ x y z, r x y z →
      G.paint X x y ≠ G.paint Y x y ∧ G.paint X x z ≠ G.paint Y x z) :
    G.Guard X Y (G.area X Y A) (G.edgeTurns r) := by
  refine ⟨G.edgeTurns_pairs use,?_⟩
  rintro x e f ⟨y,z,ey,fz,t⟩
  obtain ⟨member,op⟩ := use.good x y z t
  have reach := inside _ member
  obtain ⟨ce,cf⟩ := anti _ _ _ t
  rw [ey.paint,fz.paint] at op
  rw [ey.paint,ey.paint] at ce
  rw [fz.paint,fz.paint] at cf
  refine ⟨G.area_link reach ey (by simp) (by simp),G.area_link reach fz (by simp) (by simp),
    by simp [ey.incidence],by simp [fz.incidence],ce,?_,?_⟩
  · exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ op ce
  · exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ cf (Ne.symm op)

end TriangleFree.Graph
