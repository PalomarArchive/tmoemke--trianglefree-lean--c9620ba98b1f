-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectDegree
public import TriangleFree.ReferenceCase

@[expose] public section

/-! A book's two hub parities and its degrees away from the hubs
determine exactly whether a capacity-feasible pick fits the reference. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {K : G.Page}
    {U V U' V' : Finset G.Page}

omit [Fintype β] in
theorem LeafOn.tip_out (h : P.LeafOn T e K) : tipId e K ∉ T := by
  obtain ⟨_,_,out,_,_,H⟩ := h
  rwa [H.tip_id]

omit [Fintype β] in
theorem LeafOn.tip_card (h : P.LeafOn T e K) (U : Finset G.Page)
    (all : ∀ J ∈ U, P.LeafOn T e J) :
    (U.filter (fun J => tipId e J = tipId e K)).card = if K ∈ U then 1 else 0 := by
  rw [card_filter]
  have eq (J) (hj : J ∈ U) :
      (if tipId e J = tipId e K then (1 : ℕ) else 0) = if J = K then 1 else 0 := by
    have same : tipId e J = tipId e K ↔ J = K :=
      ⟨(all J hj).unique_tip h,fun eq => eq ▸ rfl⟩
    simp only [same]
  rw [sum_congr rfl eq]
  simp

omit [Fintype β] in
theorem LeafOn.tip_test (h : P.LeafOn T e K) (all : ∀ J ∈ U ∪ V, P.LeafOn T e J) :
    (K ∈ U ∪ V ↔ 0 < tips e (tipId e K) U V) ∧
    (K ∈ U ∩ V ↔ tips e (tipId e K) U V = 2) := by
  rw [tips,h.tip_card U (fun J j => all J (mem_union_left _ j)),
    h.tip_card V (fun J j => all J (mem_union_right _ j))]
  by_cases hu : K ∈ U <;> by_cases hv : K ∈ V <;> simp [hu,hv]

omit [Fintype β] in
theorem preserve_of_tips (src : ∀ J ∈ U ∪ V, P.LeafOn T e J)
    (dst : ∀ J ∈ U' ∪ V', P.LeafOn T e J) (eq : ∀ i ∉ T, tips e i U' V' = tips e i U V) :
    U' ∪ V' = U ∪ V ∧ U' ∩ V' = U ∩ V := by
  have both (K : G.Page) : (K ∈ U' ∪ V' ↔ K ∈ U ∪ V) ∧ (K ∈ U' ∩ V' ↔ K ∈ U ∩ V) := by
    by_cases h : P.LeafOn T e K
    · obtain ⟨hu,hi⟩ := h.tip_test src
      obtain ⟨hu',hi'⟩ := h.tip_test dst
      rw [hu,hi,hu',hi',eq _ h.tip_out]
      exact ⟨Iff.rfl,Iff.rfl⟩
    have hu : K ∉ U := fun k => h (src K (mem_union_left _ k))
    have hv : K ∉ V := fun k => h (src K (mem_union_right _ k))
    have hu' : K ∉ U' := fun k => h (dst K (mem_union_left _ k))
    have hv' : K ∉ V' := fun k => h (dst K (mem_union_right _ k))
    simp [hu,hv,hu',hv']
  exact ⟨Finset.ext fun K => (both K).1,Finset.ext fun K => (both K).2⟩

theorem HubPlan.pick_fits_iff (_R : P.HubPlan S T a b d own) (_l : P.Laws) (_ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (X : Word m) (Z : Pick G) (ok : P.PickOK T e Z) :
    P.BookFits T X e Z.1 Z.2.1 Z.2.2 ↔
      (Even (pieceCount G T e Z (G.edge e).1 + (P.fan T X e (G.edge e).1).card +
        (X e).toNat + (P.routed T X e).card) ∧
       Even (pieceCount G T e Z (G.edge e).2 + (P.fan T X e (G.edge e).2).card +
        (X e).toNat + (P.routed T X e).card) ∧
       ∀ i, i ≠ (G.edge e).1 → i ≠ (G.edge e).2 → pieceCount G T e Z i =
         tips e i (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2)) := by
  let U := P.fan T X e (G.edge e).1
  let V := P.fan T X e (G.edge e).2
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  have leaf : ∀ K ∈ U ∪ V, P.LeafOn T e K := by
    intro K hk
    rcases mem_union.mp hk with h|h
    · exact ((fan_from (G.links_edge e)).mp h).1
    · exact ((fan_from (G.links_edge e).symm).mp h).1
  have left : pieceCount G T e Z (G.edge e).1 = Z.2.1.card + Z.1.toNat := by
    simp [pieceCount,hu,countAt,arm,(G.ordered e).ne.symm,add_comm]
  have right : pieceCount G T e Z (G.edge e).2 = Z.2.2.card + Z.1.toNat := by
    simp [pieceCount,hv,countAt,arm,(G.ordered e).ne,add_comm]
  rw [BookFits,left,right]
  constructor
  · intro B
    refine ⟨by simpa only [add_assoc] using B.parity_left,
      by simpa only [add_assoc] using B.parity_right,?_⟩
    intro i ui vi
    rw [← B.tips_eq e i]
    by_cases hi : i ∈ T
    · have nil (A : Finset G.Page) (sub : A ⊆ Z.2.1 ∪ Z.2.2) :
          A.filter (fun K => tipId e K = i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro K hk
        obtain ⟨s,eq⟩ := mem_filter.mp hk
        exact (ok.1 _ (sub s)).tip_out (eq.symm ▸ hi)
      rw [tips,nil Z.2.1 subset_union_left,nil Z.2.2 subset_union_right]
      simp [pieceCount,hi,countAt,arm,ui.symm,vi.symm]
    simp [pieceCount,hi]
  rintro ⟨le,ri,eq⟩
  have matchtips : ∀ i ∉ T, tips e i Z.2.1 Z.2.2 = tips e i U V := by
    intro i ho
    have ui : i ≠ (G.edge e).1 := fun h => ho (h.symm ▸ hu)
    have vi : i ≠ (G.edge e).2 := fun h => ho (h.symm ▸ hv)
    simpa only [pieceCount,ho,↓reduceIte] using eq i ui vi
  obtain ⟨un,inter⟩ := preserve_of_tips leaf ok.1 matchtips
  exact ⟨un,inter,ok.2.1,ok.2.2,by simpa only [add_assoc] using le,
    by simpa only [add_assoc] using ri⟩

end TriangleFree.Forest.Model
