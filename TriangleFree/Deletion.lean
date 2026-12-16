-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Graph

@[expose] public section

/-! Deleting edges preserves feasibility. In particular a covered
maximizing objective assigns nonnegative weight to every edge. -/
namespace TriangleFree
namespace Graph

variable {n m : ℕ} (G : Graph n m)

/-- The selected edges of Y are a subset of those of X. -/
theorem degree_mono {X Y : Word m} (h : ∀ i, Y i = true → X i = true) (v : Fin n) :
    G.degree Y v ≤ G.degree X v := by
  unfold degree value
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ G.incidence v i := by
    unfold incidence
    split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ hn
  cases hy : Y i with
  | true => rw [h i hy]
  | false => cases X i <;> simp [bit]

theorem feasible_downward {X Y : Word m} (hx : G.Feasible X)
    (h : ∀ i, Y i = true → X i = true) : G.Feasible Y := by
  refine ⟨fun v => (G.degree_mono h v).trans (hx.1 v), ?_⟩
  intro i j k ht hi hj
  have hk := hx.2 i j k ht (h i hi) (h j hj)
  cases hy : Y k with
  | false => rfl
  | true => exact (Bool.noConfusion (hk.symm.trans (h k hy)))

def deleteEdge (X : Word m) (i : Fin m) : Word m :=
  fun j => if j = i then false else X j

theorem feasible_deleteEdge {X : Word m} (hx : G.Feasible X) (i : Fin m) :
    G.Feasible (deleteEdge X i) := by
  apply G.feasible_downward hx
  intro j hj
  by_cases he : j = i <;> simp [deleteEdge, he] at hj
  exact hj

theorem value_deleteEdge (w : Vec m) (X : Word m) {i : Fin m} (hi : X i = true) :
    value w (deleteEdge X i) = value w X - w i := by
  have hdiff : diff X (deleteEdge X i) = lower i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [diff, deleteEdge, lower, bit, hi]
    · simp [diff, deleteEdge, lower, h]
  have h := dot_diff w X (deleteEdge X i)
  rw [hdiff] at h
  have hd : dot w (lower i) = -w i := by
    simp [dot, lower]
  linarith

theorem nonnegative_of_covered {M : Word m} {w : Vec m} (hw : Best G.family w M)
    (hc : G.Covered M w) : ∀ i, 0 ≤ w i := by
  intro i
  obtain ⟨N, hn, hi⟩ := hc.1 i
  obtain ⟨hm, he⟩ := (mem_ties _ _ _ _).mp hn
  have hdel := G.feasible_deleteEdge ((G.mem_family N).mp hm) i
  have hle := hw.2 _ ((G.mem_family _).mpr hdel)
  rw [value_deleteEdge w N hi, he] at hle
  linarith

end Graph
end TriangleFree
