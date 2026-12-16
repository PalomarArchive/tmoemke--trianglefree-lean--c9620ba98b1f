-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleLayout

@[expose] public section

/-! Pairwise feasibility on the endpoints of every original edge suffices.
In a sorted triangle the first and second vertices report its three bits. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

def readEdges (f : Fin n → Star m) : Word m :=
  fun i => decide (i ∈ (f (G.edge i).1).1.val)

theorem readEdges_feasible (f : Fin n → Star m)
    (pair : ∀ i, G.starOK (stamp {(G.edge i).1, (G.edge i).2} f)) :
    G.Feasible (G.readEdges f) := by
  have ok (i : Fin m) (v : Fin n) (hv : (G.edge i).1 = v ∨ (G.edge i).2 = v)
      (hi : G.readEdges f i = true) : i ∈ (f v).1.val := by
    have left := of_decide_eq_true hi
    rcases hv with rfl|rfl
    · exact left
    · exact ((pair i).1.agree i _ _ (stamp_mem f (by simp))
        (stamp_mem f (by simp))).mp left
  constructor
  · intro v
    have sub : G.starEdges (G.readEdges f) v ⊆ (f v).1.val := by
      intro i h
      rw [mem_starEdges] at h
      exact ok i v h.1 h.2
    rw [← card_starEdges]
    exact_mod_cast (card_le_card sub).trans (f v).1.property
  · intro i j k ht hi hj
    apply Bool.eq_false_iff.mpr
    intro hk
    have ha := stamp_mem f (show (G.edge i).1 ∈ {(G.edge i).1,(G.edge i).2} by simp)
    have hb := stamp_mem f (show (G.edge i).2 ∈ {(G.edge i).1,(G.edge i).2} by simp)
    exact (pair i).1.avoid i j k ht _ _ _ _ _ _ ha ha hb
      (ok i _ (.inl rfl) hi) (ok j _ (.inl ht.1.symm) hj) (ok k _ (.inl ht.2.1.symm) hk)

end TriangleFree.Graph
