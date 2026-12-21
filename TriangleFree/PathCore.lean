-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleLayer

@[expose] public section

/-! A square path need only contain the three vertices of the seed triangle.
This lets us extend or reverse a path without changing the seed. -/
namespace TriangleFree.Graph.Visible

variable {α : Type*} [DecidableEq α]

structure Sq (R : α → α → Prop) (A : Finset α) (p : ℕ → α) (k : ℕ) : Prop where
  inj : ∀ i j, i < k → j < k → p i = p j → i = j
  adj : ∀ i j, i < k → j < k → Near i j → R (p i) (p j)
  cover : A ⊆ (Finset.range k).image p

variable {R : α → α → Prop} {A B C : Finset α}

theorem Reach.extendRoute (h : Reach R A B) (g : Reach R B C) : Reach R A C := by
  obtain ⟨k,T,t⟩ := g
  have move (i : ℕ) (hi : i ≤ k) : Reach R A (T i) := by
    induction i with
    | zero => rwa [t.src]
    | succ i ih => exact (ih (by omega)).step (t.all _ hi) (t.next _ hi)
  rw [← t.dst]
  exact move k le_rfl

theorem Reach.reverseRoute (h : Reach R A B) : Reach R B A := by
  obtain ⟨k,T,t⟩ := h
  refine ⟨k,fun i => T (k-i),by simp [t.dst],by simp [t.src],
    fun _ _ => t.all _ (by omega),?_⟩
  intro i hi
  rw [Finset.inter_comm, show k-i = k-(i+1)+1 by omega]
  exact t.next _ (by omega)

theorem Reach.rebase [Fintype α] (h : Reach R A B) : component R A = component R B := by
  ext x
  simp only [component,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨C,g,hx⟩ => ⟨C,h.reverseRoute.extendRoute g,hx⟩,
    fun ⟨C,g,hx⟩ => ⟨C,h.extendRoute g,hx⟩⟩

end TriangleFree.Graph.Visible
