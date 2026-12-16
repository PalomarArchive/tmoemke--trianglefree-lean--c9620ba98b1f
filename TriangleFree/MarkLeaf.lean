-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkLeafPair

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g i j : Fin m} {K L : G.Page} {X Y M N : Word m}

omit [Fintype β] in
theorem Leaf.reverse (h : P.Leaf T M N e K) : P.Leaf T N M e K := by
  refine ⟨h.1,fun i hi => ?_,h.2.2⟩
  rw [tint,Bool.or_comm]
  exact h.2.1 i hi

omit [Fintype β] in
theorem LeafPairs.reverse {J} (h : P.LeafPairs T M N e J) : P.LeafPairs T N M e J := by
  refine ⟨h.1,?_,fun K hk => h.2.2 K hk.reverse⟩
  intro v i j turn
  obtain ⟨K,hk,ki,kj,hit,ne,_⟩ := h.2.1 _ _ _ turn
  obtain ⟨_,_,_,_,_,_,eq⟩ := h.2.1 _ _ _ ((h.1 v).swap turn)
  exact ⟨K,hk.reverse,ki,kj,hit,ne.symm,eq.symm⟩

/-- All visible leaves of one book receive opposite-color turns
simultaneously. Leaves with two spokes of one color compete for
distinct ends of the tree edge. The others use their own tips. -/
theorem HubPlan.leaf_pairs (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : ∀ i, G.degree M i ≤ 2) (hn : ∀ i, G.degree N i ≤ 2)
    (am : P.AvoidBundle T M) (an : P.AvoidBundle T N) (he : e ∈ P.treeEdges T) :
    ∃ J : Fin n → Fin m → Fin m → Prop, (∀ v, Prescription (J v)) ∧
      (∀ v i j, J v i j → ∃ K, P.Leaf T M N e K ∧ i ∈ K.val ∧ j ∈ K.val ∧
        ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ M i ≠ N i ∧ M j = N i) ∧
      (∀ K, P.Leaf T M N e K → ∃ v i j, J v i j ∧ i ∈ K.val ∧ j ∈ K.val) := by
  cases x : M e
  · cases y : N e
    · refine ⟨fun _ _ _ => False,fun _ => ⟨False.elim,False.elim,fun h => h.elim⟩,
        fun _ _ _ h => h.elim,?_⟩
      rintro K ⟨_,vis,_,_,_,_,_,_,H⟩
      have on := vis e H.mem
      simp [tint,x,y] at on
    obtain ⟨J,h⟩ := R.leaf_selected l ev hn hm an am he y
    exact ⟨J,h.reverse⟩
  exact R.leaf_selected l ev hm hn am an he x

end TriangleFree.Forest.Model
