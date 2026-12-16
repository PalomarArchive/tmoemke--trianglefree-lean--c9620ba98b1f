-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectLeaf
public import TriangleFree.CollectDegree

@[expose] public section

/-! The two spokes of each leaf share one private tip in the book
graph. Saturating that tip removes exactly the bonuses paid to both
spokes. Other vertices do not contribute to this deduction. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m k : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {K : G.Page}
    {H : Graph n k} {edge : Fin k → Fin m} {page : H.Page → G.Page}

noncomputable def pieceFee (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) : Vec n :=
  fun i => ∑ K ∈ P.leaves T e, if tipId e K = i then
    P.extraAt T own a b e (G.edge e).1 (G.edge e).2 K +
    P.extraAt T own a b e (G.edge e).2 (G.edge e).1 K else 0

theorem pieceFee_nn (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (i : Fin n) : 0 ≤ P.pieceFee T own a b e i := by
  apply sum_nonneg
  intro K _
  split
  · exact add_nonneg (P.extraAt_nonneg _ _ _ _ _ _ _ _) (P.extraAt_nonneg _ _ _ _ _ _ _ _)
  exact le_rfl

theorem pieceFee_sum (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (D : Vec n) :
    (∑ i, P.pieceFee T own a b e i * D i) =
      ∑ K ∈ P.leaves T e, (P.extraAt T own a b e (G.edge e).1 (G.edge e).2 K +
        P.extraAt T own a b e (G.edge e).2 (G.edge e).1 K) * D (tipId e K) := by
  simp only [pieceFee,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [Fintype β] in
theorem LeafOn.fan_contribution (leaf : P.LeafOn T e K) (X : Word m) (link : G.Links e u v) :
    ((P.fan T X e u).filter fun L => tipId e L = tipId e K).card =
      if K ∈ P.fan T X e u then 1 else 0 := by
  rw [card_filter]
  have eq (L) (hl : L ∈ P.fan T X e u) :
      (if tipId e L = tipId e K then (1 : ℕ) else 0) = if L = K then 1 else 0 := by
    have same : tipId e L = tipId e K ↔ L = K :=
      ⟨(((fan_from link).mp hl).1.unique_tip leaf),fun h => h ▸ rfl⟩
    simp only [same]
  rw [sum_congr rfl eq]
  simp

omit [Fintype β] in
theorem LeafOn.saturation (leaf : P.LeafOn T e K) (X : Word m) :
    max (0 : ℚ) (pieceCount G T e (P.decodeBook T e X) (tipId e K) - 1) =
      if K ∈ P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2 then 1 else 0 := by
  have out : tipId e K ∉ T := by
    obtain ⟨_,_,out,_,_,J⟩ := leaf
    rwa [J.tip_id]
  rw [pieceCount,ite_eq_right out]
  simp only [decodeBook,tips,leaf.fan_contribution X (G.links_edge e),
    leaf.fan_contribution X (G.links_edge e).symm]
  by_cases hu : K ∈ P.fan T X e (G.edge e).1 <;>
    by_cases hv : K ∈ P.fan T X e (G.edge e).2 <;> norm_num [hu,hv]

theorem HubPlan.piece_fee (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (C : G.Cut (P.ledger T e)ᶜ H edge page) (X : Word m) :
    (∑ i, P.pieceFee T own a b e i * max 0 (H.degree (X ∘ edge) i - 1)) =
      ∑ K ∈ P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2,
        (P.extraAt T own a b e (G.edge e).1 (G.edge e).2 K +
          P.extraAt T own a b e (G.edge e).2 (G.edge e).1 K) := by
  have sub : P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2 ⊆ P.leaves T e := fun _ h =>
    mem_leaves.mpr (((fan_from (G.links_edge e)).mp (mem_inter.mp h).1).1)
  rw [P.pieceFee_sum T own a b e (fun i => max 0 (H.degree (X ∘ edge) i - 1)),
    ← inter_eq_right.mpr sub,← sum_ite_mem]
  refine sum_congr rfl fun K hk => ?_
  rw [R.piece_degree l ev he C X,(mem_leaves.mp hk).saturation X]
  simp only [mul_ite,mul_one,mul_zero]

end TriangleFree.Forest.Model
