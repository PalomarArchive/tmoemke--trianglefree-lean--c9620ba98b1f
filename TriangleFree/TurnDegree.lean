-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnSector
public import TriangleFree.NetDegreeCount

@[expose] public section

/-! The two reports count a common edge twice. Only edges with one
occurrence need signs, while the column total gives the screen's parity. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) (M N : Word m)

theorem multAt_row (F : Finset (Fin m)) (i : Fin m) :
    Even (∑ v, G.multAt M N F i v) := by
  have eq : ∑ v ∈ ({(G.edge i).1,(G.edge i).2} : Finset _), G.multAt M N F i v =
      ∑ v, G.multAt M N F i v := by
    refine sum_subset (subset_univ _) ?_
    intro v _ hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    simp [multAt,Ne.symm hn.1,Ne.symm hn.2]
  rw [← eq, sum_pair (G.ordered i).ne]
  simp only [multAt, true_or, or_true, and_true]
  exact ⟨_,rfl⟩

theorem multAt_odd (F : Finset (Fin m)) (i : Fin m) (v : Fin n) :
    Odd (G.multAt M N F i v) ↔
      i ∈ F ∧ ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ M i ≠ N i := by
  rw [multAt]
  split
  next h =>
    simp only [h.1,h.2,true_and]
    cases M i <;> cases N i <;> decide
  next h =>
    simp only [Nat.odd_iff]
    tauto

theorem multAt_col (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) (v : Fin n) :
    (∑ i, G.multAt M N (G.sector R A) i v) =
      multi (G.paint M) (G.paint N) (Link R A) (component R A) v := by
  rw [multi,← G.net_degree_count R A M v,← G.net_degree_count R A N v,
    card_filter,card_filter,← sum_add_distrib]
  have sub : ∑ i ∈ G.sector R A, G.multAt M N (G.sector R A) i v =
      ∑ i, G.multAt M N (G.sector R A) i v := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hn
    simp [multAt,hn]
  rw [← sub]
  refine sum_congr rfl fun i hi => ?_
  change i ∈ G.sector R A at hi
  by_cases hit : (G.edge i).1 = v ∨ (G.edge i).2 = v <;>
    simp [multAt,hi,hit,Bool.toNat]

theorem multAt_out (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) {v : Fin n}
    (hv : v ∉ component R A) : (∑ i, G.multAt M N (G.sector R A) i v) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  apply ite_eq_right
  rintro ⟨hi,h⟩
  obtain ⟨B,hB,a,b⟩ := (mem_filter.mp hi).2.2
  apply hv
  refine mem_filter.mpr ⟨mem_univ _,B,hB,?_⟩
  rcases h with e|e
  · rw [← e]; exact a
  rw [← e]; exact b

end TriangleFree.Graph
