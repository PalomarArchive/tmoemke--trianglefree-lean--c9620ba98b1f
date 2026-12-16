-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EntryMarginal
public import TriangleFree.StarSystem

@[expose] public section

namespace TriangleFree
open Finset
variable {n m k : ℕ}

namespace Query
variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
    {s : Finset (V × A)} {D : Spec V A m} {M : Word m}

theorem dir_entry (b : Bool) {x : ℚ} (h : SmallEntry k x) : SmallEntry k (dir b * x) := by
  cases b <;> simp only [dir,Bool.false_eq_true,↓reduceIte,one_mul,neg_mul]
  · exact h
  exact h.neg

omit [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A] in
theorem edge_entry (r : Row V A k m) (i : Fin m) : SmallEntry 1 (edge r i) := by
  rcases r with s | s | ⟨s,v,b⟩ | ⟨j,b⟩
  · exact SmallEntry.zero _
  · exact SmallEntry.zero _
  · exact SmallEntry.zero _
  exact dir_entry b (SmallEntry.indicator (by decide : 0 < 1) (j = i))

theorem aux_entry (D : Spec V A m) (M : Word m) (hk : 0 < k)
    (r : Row V A k m) (j : Fin (dim V A k)) : SmallEntry k (aux D M k r j) := by
  rcases r with s | s | ⟨s,v,b⟩ | ⟨i,b⟩
  · exact (SmallEntry.indicator hk (index k s.val = j)).neg
  · rw [aux]
    split
    · exact SmallEntry.zero _
    exact SmallEntry.indicator hk (index k s.val = j)
  · rw [aux]
    split
    · exact dir_entry b (marginal_entry (by assumption) v j)
    exact SmallEntry.zero _
  exact (dir_entry b ((output_entry (D := D) (M := M) hk i j).mono hk)).neg

/-- Entire homogeneous query matrix, without any restriction to
coherent records. The edge columns have the stronger unit bound. -/
theorem Spec.matrix_entries (D : Spec V A m) (M : Word m) (hk : 0 < k) :
    (∀ i j, SmallEntry k ((D.matrix M k).edgeRow i j)) ∧
    (∀ i j, SmallEntry k ((D.matrix M k).auxRow i j)) := by
  let idx := (Fintype.equivFin (Row V A k m)).symm
  exact ⟨fun i j => (edge_entry (idx i) j).mono hk,
    fun i j => aux_entry D M hk (idx i) j⟩

end Query

open scoped Classical
theorem Graph.system_entries (G : Graph n m) (M : Word m) (hk : 0 < k) :
    (∀ i j, SmallEntry k ((G.system k M).edgeRow i j)) ∧
    (∀ i j, SmallEntry k ((G.system k M).auxRow i j)) :=
  (G.starSpec (G.Screen M)).matrix_entries M hk

end TriangleFree
