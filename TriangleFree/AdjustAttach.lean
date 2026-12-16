-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchConnected

@[expose] public section

/-! A new vertex adjacent to an eligible tree has only one neighbor in
that tree. Thus its marginal loss is the same at every such attachment. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {u v x : Fin n} {U : Finset (Fin n)}

theorem Tree.attach (t : P.Tree U) (l : P.Laws) (hu : u ∈ U) (a : P.Adj x u) :
    P.Tree (insert x U) := by
  have reach : ∀ i ∈ insert x U, Relation.EqvGen (P.Within (insert x U)) i u := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact .rel _ _ ⟨mem_insert_self _ _,mem_insert_of_mem hu,a⟩
    obtain ⟨_,sub,_,_,_,r⟩ := t u hu i hi
    exact (r.reverse l).within (fun _ hv => mem_insert_of_mem (sub hv))
  exact (P.tree_iff _).mpr fun i hi j hj =>
    .trans i u j (reach i hi) (.symm j u (reach j hj))

theorem Tree.attach_loss (t : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (hu : u ∈ U) (a : P.Adj x u) (out : x ∉ U) :
    P.loss (insert x U) = P.loss U + P.fee x u := by
  have s := (t.attach l hu a).settled l ev
  obtain ⟨e,h,g⟩ := a
  have tip : P.Tip (insert x U) x u e := by
    refine ⟨mem_insert_self _ _,mem_insert_of_mem hu,h,g,?_⟩
    intro v hv b
    obtain ⟨_,sub,_,_,_,r⟩ := t v ((mem_insert.mp hv).resolve_left b.ne.symm) u hu
    by_contra ne
    exact out (sub (r.middle l ne b.symm ⟨e,h,g⟩))
  have eq := s.price x u e tip
  rw [erase_insert out] at eq
  unfold loss
  linarith only [eq]

theorem single_tree (P : Model G β) (u : Fin n) : P.Tree {u} := by
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  exact ⟨_,Subset.rfl,_,_,_,.point _⟩

theorem Adj.tree_pair (a : P.Adj u v) (l : P.Laws) : P.Tree {u,v} :=
  (P.single_tree v).attach l (mem_singleton_self _) a

end TriangleFree.Forest.Model
