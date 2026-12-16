-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTriOrder

@[expose] public section

namespace TriangleFree.Wiring
open Finset TriangleGate Forest.Model
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {K : G.Page}

namespace TriOrder
variable (q : TriOrder K)

/-- Testing the three graph incidences as edge weights gives exactly
the selector of the two ports at that vertex. -/
theorem physical_load (A : Word 6) (X : Word m)
    (same : loads vertex A = deg (X ∘ q.e)) (i : Fin n) :
    (∑ j, if q.u (vertex j) = i then bit (A j) else 0) =
      ∑ e ∈ K.val, G.incidence i e * bit (X e) := by
  rw [← q.local_value,← value_equation vertex _ same]
  simp [value,q.local_prices]

noncomputable def tile (w : Vec m) :
    Tile G w K.val (fun X => ¬∀ e ∈ K.val, X e = true) where
  cell := ⟨6,domain, value (fun i => prices (w ∘ q.e) (vertex i)),triangle_exchange _⟩
  loc j := q.u (vertex j)
  valid X Y eq h full := h (fun i hi => (eq i hi).trans (full i hi))
  read X ok := by
    obtain ⟨adm,same,pay⟩ := triangle_encode ((q.proper_iff X).mpr ok)
    exact ⟨_,adm,q.physical_load _ _ same,(pay (w ∘ q.e)).trans (q.local_value w X)⟩
  write A ok := by
    obtain ⟨Z,hZ,same,pay⟩ := triangle_realize ok
    obtain ⟨X,rfl,_⟩ := q.extend Z
    exact ⟨X,(q.proper_iff _).mp hZ,q.physical_load _ _ same,
      (pay (w ∘ q.e)).trans (q.local_value w X)⟩

end TriOrder

noncomputable def pageTile (G : Graph n m) (w : Vec m) (K : G.Page) :
    Tile G w K.val (fun X => ¬∀ e ∈ K.val, X e = true) :=
  (triOrder K).tile w

end TriangleFree.Wiring
