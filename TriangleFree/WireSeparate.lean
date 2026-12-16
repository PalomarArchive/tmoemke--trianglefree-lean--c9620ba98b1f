-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireSepIndex
public import TriangleFree.WireEdgeTile
public import TriangleFree.WireTri

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m : ℕ}

open TriangleFree.Wiring.Separation

noncomputable def separatedTile (G : Graph n m) (T : Finset G.Page) (w : Vec m) :
    ∀ i, Tile G w (block T i) (admissible T i)
  | .inl K => pageTile G w K.val
  | .inr e => edgeTile G w e.val

/-- At the final stage each retained triangle gets one six-slot gate,
and each remaining ordinary edge gets one two-slot equality gate. -/
noncomputable def separated (G : Graph n m) (T : Finset G.Page) (w : Vec m) :
    Panel n := Tile.panel (separatedTile G T w)

variable {G : Graph n m} {T : Finset G.Page}

theorem separated_read (w : Vec m)
    (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val)
    {X : Word m} (avoid : G.Avoids T X) :
    ∃ A : (separated G T w).State, (separated G T w).Valid A ∧
      (∀ i, (separated G T w).load A i = G.degree X i) ∧ (separated G T w).score A = value w X := by
  obtain ⟨A,h⟩ := Tile.read_all (separatedTile G T w) ((avoids_iff T X).mp avoid)
  exact ⟨A,h.admissible,h.load_eq (partition T sep),h.score_eq (partition T sep)⟩

theorem separated_write {w : Vec m}
    (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val)
    {A : (separated G T w).State} (valid : (separated G T w).Valid A) :
    ∃ X, G.Avoids T X ∧
      (∀ i, (separated G T w).load A i = G.degree X i) ∧ (separated G T w).score A = value w X := by
  obtain ⟨X,h⟩ := Tile.write_all (separatedTile G T w) (partition T sep) valid
  exact ⟨X,(avoids_iff T X).mpr h.ok_at,h.load_eq (partition T sep),h.score_eq (partition T sep)⟩

end TriangleFree.Wiring
