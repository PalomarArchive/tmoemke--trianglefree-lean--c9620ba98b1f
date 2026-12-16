-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireLayout
public import TriangleFree.WireTreePoint

@[expose] public section

namespace TriangleFree.Wiring.Panel.Layout
open Finset
open scoped Classical

theorem report_last {n m : ℕ} {G : Graph n m} {M : Word m} {T : Finset G.Page} {w : Vec m}
    {Z : (separated G T w).State}
    (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val)
    (read : Tile.Represents (separatedTile G T w) M Z) {X : Word m} (hx : G.Feasible X) :
    ∃ Y : (separated G T w).State, (separated G T w).Valid Y ∧
      (∀ i, (separated G T w).load Y i = G.degree X i) ∧
      ∀ i, (∑ e, (last G T w sep).coeff i e * (bit (X e) - bit (M e))) ≤
        ((separated G T w).cell i).F (Y i) - ((separated G T w).cell i).F (Z i) := by
  have avoid : G.Avoids T X := fun K _ => ((G.feasible_iff_avoids X).mp hx).2 K (mem_univ _)
  obtain ⟨Y,h⟩ := Tile.read_all (separatedTile G T w) ((Separation.avoids_iff T X).mp avoid)
  refine ⟨Y,h.admissible,h.load_eq (Separation.partition T sep),?_⟩
  intro i
  exact ((Separation.coeff_delta T id w Function.injective_id i M X).trans
    (congrArg₂ (· - ·) (h.gain i).symm (read.gain i).symm)).le

end TriangleFree.Wiring.Panel.Layout
