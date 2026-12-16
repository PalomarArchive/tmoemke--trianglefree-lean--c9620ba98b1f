-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetBlocks

@[expose] public section

/-! Only the first copy uses triangle blocks. All second-copy and slack
edges have individual labels, independently of visibility. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical

variable {n m : ℕ} (G : Graph n m) (M N : DoubleWord n m)

noncomputable def firstPartition (e : DLink n m) : Finset (DLink n m) :=
  match e with
  | .inl (false,i) => G.partitionNet M N (.inl (false,i))
  | _ => {e}

theorem first_self (e : DLink n m) : e ∈ G.firstPartition M N e := by
  rcases e with ⟨b,i⟩|⟨v,t⟩
  · cases b
    · exact G.partition_self M N _
    · exact mem_singleton_self _
  · exact mem_singleton_self _

theorem first_fiber (A : Finset (Fin n)) (t : Tri (G.unionAdj (first M) (first N)) A)
    (e : DLink n m) :
    G.firstPartition M N e = G.block false (G.unionAdj (first M) (first N)) A ↔
      e ∈ G.block false (G.unionAdj (first M) (first N)) A := by
  constructor
  · intro eq
    rw [← eq]
    exact G.first_self M N e
  intro h
  rcases e with ⟨b,i⟩|⟨v,u⟩
  · have eq := ((G.block_mem _ _ _ _ _).mp h).1
    subst b
    exact (G.block_fiber M N false A t _).mpr h
  · exact (G.block_slack _ _ _ _ _ h).elim

theorem first_trivial {e : DLink n m} (h : G.firstPartition M N e = {e})
    (f : DLink n m) (g : G.firstPartition M N f = G.firstPartition M N e) : f = e := by
  have k := G.first_self M N f
  rwa [g,h,mem_singleton] at k

theorem first_cases (e : DLink n m) :
    (∀ f, G.firstPartition M N f = G.firstPartition M N e → f = e) ∨
    ∃ A, Tri (G.unionAdj (first M) (first N)) A ∧
      G.firstPartition M N e = G.block false (G.unionAdj (first M) (first N)) A := by
  rcases e with ⟨b,i⟩|⟨v,t⟩
  · cases b
    · let R := G.unionAdj (side M false) (side N false)
      by_cases h : ∃ A, Tri R A ∧ Link R A (G.edge i).1 (G.edge i).2
      · obtain ⟨A,t,l⟩ := h
        exact .inr ⟨A,t,(G.first_fiber M N A t _).mpr
          ((G.block_mem _ _ _ _ _).mpr ⟨rfl,l⟩)⟩
      · left
        apply G.first_trivial M N
        rw [firstPartition,partitionNet]
        rw [dite_eq_right h]
    · exact .inl (G.first_trivial M N rfl)
  · exact .inl (G.first_trivial M N rfl)

theorem first_singleton (i : Fin m)
    (no : ¬∃ A, Tri (G.unionAdj (first M) (first N)) A ∧
      (G.edge i).1 ∈ A ∧ (G.edge i).2 ∈ A) :
    ∀ e, G.firstPartition M N e = G.firstPartition M N (.inl (false,i)) → e = .inl (false,i) := by
  apply G.first_trivial M N
  rw [firstPartition,partitionNet]
  split
  · rename_i h
    obtain ⟨_,_,_,A,g,x,y⟩ := h
    exact (no ⟨A,g.end_tri,x,y⟩).elim
  · rfl

end TriangleFree.Graph
