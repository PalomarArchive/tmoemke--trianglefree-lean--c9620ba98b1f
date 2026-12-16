-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SlotProject

@[expose] public section

/-! At a nonincident hub both slots have zero load, so a single
parity formula works at every hub of the tree. -/
namespace TriangleFree.Forest.Model
open Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β)
  {T : Finset (Fin n)} {e : Fin m} {Z : Pick G} {Y : Word (n+n)}

theorem boundary_hub (bd : P.Boundary T e (projectAt G e) Z Y) {i : Fin n} (hi : i ∈ T) :
    Y (secondPort i) = false ∧ Even ((Y (firstPort i)).toNat + pieceCount G T e Z i) := by
  have ports := P.boundary_ports bd i
  split at ports
  · exact ports
  · rename_i h
    obtain ⟨hu,hv⟩ := not_or.mp h
    have zero : pieceCount G T e Z i = 0 := by
      simp [pieceCount,hi,countAt,arm,Ne.symm hu,Ne.symm hv]
    rw [Tag.units_pair,zero] at ports
    rw [zero,firstPort,secondPort]
    cases a : Y (Fin.castAdd n i) <;> cases b : Y (Fin.natAdd n i) <;>
      rw [a,b] at ports <;> simp at ports ⊢

theorem boundary_tip [Fintype β] (he : e ∈ P.treeEdges T)
    (bd : P.Boundary T e (projectAt G e) Z Y) {i : Fin n} (hi : i ∉ T) :
    Tag.units (Fin.append id id) Y i = pieceCount G T e Z i := by
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  have away : ¬ (i = (G.edge e).1 ∨ i = (G.edge e).2) := by
    rintro (rfl|rfl)
    · exact hi hu
    · exact hi hv
  simpa only [away,↓reduceIte] using P.boundary_ports bd i

theorem even_totals {α : Type} (E : Finset α) (f g : α → ℕ)
    (h : ∀ i ∈ E, Even (f i + g i)) (u : ℕ) :
    Even ((∑ i ∈ E, f i) + u) ↔ Even ((∑ i ∈ E, g i) + u) := by
  have total : Even ((∑ i ∈ E, f i) + ∑ i ∈ E, g i) := by
    rw [← sum_add_distrib]
    apply even_sum
    exact h
  rw [Nat.even_add,Nat.even_add,Nat.even_add.mp total]

end TriangleFree.Forest.Model
