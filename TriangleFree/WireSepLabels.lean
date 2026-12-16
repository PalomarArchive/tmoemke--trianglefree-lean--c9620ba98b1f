-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireSepCounts

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m : ℕ}

open TriangleGate TriangleFree.Wiring.Separation
variable {G : Graph n m} {T : Finset G.Page} {w : Vec m} {X Y : Word m}

/-- Occupied bits grouped by physical vertex, with a different group
for every retained triangle or single edge. -/
noncomputable def cellLoad (A : (separated G T w).State) (i : Index T) (v : Fin n) : ℚ :=
  ∑ j, if (separatedTile G T w i).loc j = v then bit (A i j) else 0

variable {A B : (separated G T w).State}

theorem cell_of_loads (i : Index T)
    (good : admissible T i X)
    (same : ∀ v, cellLoad A i v = ∑ e ∈ block T i, G.incidence v e * bit (X e)) :
    A i ∈ (separatedTile G T w i).cell.S ∧
      (separatedTile G T w i).cell.F (A i) = ∑ e ∈ block T i, w e * bit (X e) := by
  cases i with
  | inl K =>
    let q := triOrder K.val
    have eq := (q.loads_iff _ X).mp same
    have valid := valid_degree ((q.proper_iff X).mpr good)
    rw [← eq] at valid
    exact ⟨(TriangleGate.mem_domain _).mpr ⟨fun _ _ => trivial,valid⟩,
      (value_equation vertex (w ∘ q.e) eq).trans (q.local_value w X)⟩
  | inr e =>
    obtain ⟨a,b⟩ := single_load e.val _ X same
    refine ⟨(mem_edgeCell (w e.val) _).mpr (a.trans b.symm),?_⟩
    change w e.val * bit (A (.inr e) (0 : Fin 2)) = ∑ d ∈ ({e.val} : Finset _), w d * bit (X d)
    rw [sum_singleton,a]

/-- Every relabeling with the specified occurrence counts represents
the same edge choice, with exactly its score at every single gate. -/
theorem separated_labels_iff :
    Tile.Represents (separatedTile G T w) X A ↔ G.Avoids T X ∧
      ∀ i v, cellLoad A i v = ∑ e ∈ block T i, G.incidence v e * bit (X e) := by
  refine ⟨fun h => ⟨(avoids_iff T X).mpr h.ok_at,h.load⟩,?_⟩
  rintro ⟨avoid,loads⟩
  have good := (avoids_iff T X).mp avoid
  have all := fun i => cell_of_loads (A := A) i (good i) (loads i)
  exact ⟨good,⟨fun i => (all i).1,fun _ => rfl⟩,loads,fun i => (all i).2⟩

theorem relabel (h : Tile.Represents (separatedTile G T w) X A)
    (same : ∀ i v, cellLoad B i v = cellLoad A i v) :
    Tile.Represents (separatedTile G T w) X B :=
  separated_labels_iff.mpr ⟨(separated_labels_iff.mp h).1,
    fun i v => (same i v).trans (h.load i v)⟩

theorem separated_unique (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val)
    (x : Tile.Represents (separatedTile G T w) X A)
    (y : Tile.Represents (separatedTile G T w) Y B)
    (same : ∀ i v, cellLoad A i v = cellLoad B i v) : X = Y := by
  have eq (i : Index T) (v) : (∑ e ∈ block T i, G.incidence v e * bit (X e)) =
      ∑ e ∈ block T i, G.incidence v e * bit (Y e) :=
    (x.load i v).symm.trans ((same i v).trans (y.load i v))
  funext e
  obtain ⟨K|f,he,_⟩ := partition T sep e
  · exact (triOrder K.val).unique_word (eq (.inl K)) e he
  have ef : e = f.val := mem_singleton.mp he
  have one := eq (.inr f) (G.edge e).1
  apply bit_injective
  simpa only [block,sum_singleton,← ef,Graph.incidence,true_or,ite_true,one_mul] using one

theorem separated_decode (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val)
    (valid : (separated G T w).Valid A) :
    ∃! X, Tile.Represents (separatedTile G T w) X A := by
  obtain ⟨X,h⟩ := Tile.write_all (separatedTile G T w) (partition T sep) valid
  exact ⟨X,h,fun _ other => separated_unique sep other h (fun _ _ => rfl)⟩

end TriangleFree.Wiring
