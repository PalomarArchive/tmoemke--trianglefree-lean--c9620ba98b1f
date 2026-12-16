-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnSector
public import TriangleFree.StarProbe

@[expose] public section

/-! A legal answer fixes both degree-two words at its vertex.
On the first side its ordinary positions coincide with the corresponding
incidences of the union of edge reports, using only coherence. -/
namespace TriangleFree.Graph
open Finset Query DoubleWord Ordinary
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {v : Fin n} {s : Transcript n m} {a : Star m}

theorem star_old (M : Word m) (v : Fin n) (i : Fin m) :
    G.slots (G.double M) false v (Fin.castAdd 2 i) =
      if (G.edge i).1 = v ∨ (G.edge i).2 = v then M i else false := by
  by_cases hit : (G.edge i).1 = v ∨ (G.edge i).2 = v <;> simp [side,hit]

theorem star_new (coh : Coherent s) (ok : G.starOK s) (ha : (v,a) ∈ s) (i : Fin m) :
    starSlots a false (Fin.castAdd 2 i) =
      if (G.edge i).1 = v ∨ (G.edge i).2 = v then reported s i else false := by
  rw [starSlots_ordinary]
  change decide (i ∈ a.1.val) = _
  split
  next hit =>
    rw [Bool.eq_iff_iff,decide_eq_true_eq,reported_iff]
    refine ⟨fun h => ⟨v,a,ha,h⟩,?_⟩
    rintro ⟨u,b,hb,j⟩
    exact (ok.1.consensus coh i hb ha (ok.1.incident u b hb i j) hit).mp j
  next miss =>
    exact decide_eq_false (fun h => miss (ok.1.incident v a ha i h))

theorem star_old_two {M : Word m} (hm : G.Feasible M) (b : Bool) (v : Fin n) :
    (univ.filter fun i => G.slots (G.double M) b v i = true).card = 2 := by
  simpa [Bool.toNat] using G.slots_count (G.double_feasible hm) b v

theorem star_new_two (ok : G.starOK s) (ha : (v,a) ∈ s) (b : Bool) :
    (univ.filter fun i => starSlots a b i = true).card = 2 := by
  have two := ((mem_domain G _ _).mp
    (word_valid G (site n (b,v)) a ok (by simpa using ha))).2
  have eq : ((univ.filter fun i => starSlots a b i = true).card : ℚ) = 2 := by
    simpa [word,bit] using two
  exact_mod_cast eq

theorem star_changed (coh : Coherent s) (ok : G.starOK s) (ha : (v,a) ∈ s)
    (M : Word m) (i : Fin m) :
    G.slots (G.double M) false v (Fin.castAdd 2 i) ≠ starSlots a false (Fin.castAdd 2 i) ↔
      ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ M i ≠ reported s i := by
  rw [G.star_old,G.star_new coh ok ha]
  by_cases hit : (G.edge i).1 = v ∨ (G.edge i).2 = v <;> simp [hit]

end TriangleFree.Graph
