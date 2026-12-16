-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTriTrails
public import TriangleFree.WireSepCounts

@[expose] public section

namespace TriangleFree.Wiring
open Finset TriangleGate Forest.Model
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {K : G.Page}

namespace TriOrder
variable (q : TriOrder K)

theorem edge_mem (i : Fin 3) : q.e i ∈ K.val := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [q.frame.eq]

theorem edge_surj {e : Fin m} (he : e ∈ K.val) : ∃ i, q.e i = e := by
  simp only [q.frame.eq,mem_insert,mem_singleton] at he
  rcases he with h|h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩

end TriOrder
end TriangleFree.Wiring
