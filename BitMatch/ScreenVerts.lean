-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.CellsList
public import BitMatch.ScreenTime

@[expose] public section

/-! Ordered vertex lists allow intersection sizes, degrees and signed sums
to be computed without repeated terms even when the triangle table repeats. -/
namespace BitMatch.Scan
open Finset
variable {n : ℕ}

def verts (A : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter fun i => decide (i ∈ A)).map Fin.val

@[simp] theorem mem_verts (A : Finset (Fin n)) (x : Fin n) : x.val ∈ verts A ↔ x ∈ A :=
  enum_mem (xs := List.finRange n) (by simp) Fin.val_injective A x

@[simp] theorem verts_inj (A B : Finset (Fin n)) : verts A = verts B ↔ A = B := by
  refine ⟨fun h => ?_, congrArg verts⟩
  ext i
  rw [← mem_verts, ← mem_verts, h]

theorem verts_range (f : ℕ → Bool) :
    (List.range n).filter f = verts (univ.filter fun i : Fin n => f i.val = true) := by
  rw [enum_fin, List.filter_map]
  simp [verts,Function.comp_def]

@[simp] theorem all_verts (A : Finset (Fin n)) (f : ℕ → Bool) :
    (verts A).all f = true ↔ ∀ i ∈ A, f i.val = true := by
  simp [verts, ← imp_iff_not_or]

@[simp] theorem size_verts (A : Finset (Fin n)) : (verts A).length = A.card :=
  enum_size (xs := List.finRange n) (by simp) (List.nodup_finRange n) Fin.val A

theorem filter_verts (A : Finset (Fin n)) (f : ℕ → Bool) :
    (verts A).filter f = verts (A.filter fun i => f i.val = true) := by
  rw [verts, List.filter_map, List.filter_filter, verts]
  simp [Bool.and_comm]

@[simp] theorem sum_verts (A : Finset (Fin n)) (f : ℕ → ℤ) :
    ((verts A).map f).sum = ∑ i ∈ A, f i.val := by
  rw [verts, List.map_map, ← List.sum_toFinset _ ((List.nodup_finRange n).filter _),
    show ((List.finRange n).filter fun i => decide (i ∈ A)).toFinset = A by ext; simp]
  rfl

theorem exists_range (n : ℕ) (f : ℕ → Prop) :
    (∃ i ∈ List.range n, f i) ↔ ∃ i : Fin n, f i.val := by
  simp [Fin.exists_iff]

end BitMatch.Scan
