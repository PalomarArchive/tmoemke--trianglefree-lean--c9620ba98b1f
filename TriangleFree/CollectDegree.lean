-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectLeaf
public import TriangleFree.CollectGraph
public import TriangleFree.CollectEdges

@[expose] public section

/-! The two hub loads and all the tip loads of a book are the actual
degrees in its graph. There is at most one page per tip in that book,
so only the two hub capacity inequalities must be imposed explicitly. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m k : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m}
    {H : Graph n k} {edge : Fin k → Fin m} {page : H.Page → G.Page}

theorem restricted_degree {F : Finset (Fin m)} (C : G.Cut Fᶜ H edge page)
    (X : Word m) (i : Fin n) : H.degree (X ∘ edge) i =
      ((∑ t ∈ F.filter (fun t => X t = true), countAt G i t : ℕ) : ℚ) := by
  have split := F.sum_add_sum_compl (fun t => G.incidence i t * bit (X t))
  have eq := add_right_cancel ((C.degree X i).symm.trans split.symm)
  rw [eq,sum_filter,Nat.cast_sum]
  exact sum_congr rfl fun t _ => by cases X t <;> simp [bit,countAt_cast]

theorem HubPlan.piece_degree (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (C : G.Cut (P.ledger T e)ᶜ H edge page)
    (X : Word m) (i : Fin n) :
    H.degree (X ∘ edge) i = (pieceCount G T e (P.decodeBook T e X) i : ℚ) := by
  rw [restricted_degree C,R.ledger_sum l ev he X (countAt G i),Nat.cast_inj]
  by_cases hi : i ∈ T
  · rw [P.fan_count X hi,P.fan_count X hi]
    simp only [pieceCount,decodeBook,arm,hi,↓reduceIte]
    cases X e <;> simp
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  have left : (G.edge e).1 ≠ i := fun eq => hi (eq ▸ hu)
  have right : (G.edge e).2 ≠ i := fun eq => hi (eq ▸ hv)
  rw [P.fan_tips X e hu hi,P.fan_tips X e hv hi]
  simp [countAt,pieceCount,decodeBook,tips,hi,left,right]

theorem HubPlan.piece_iff (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (C : G.Cut (P.ledger T e)ᶜ H edge page)
    (X : Word m) :
    (∀ i, H.degree (X ∘ edge) i ≤ 2) ↔ P.PickOK T e (P.decodeBook T e X) := by
  let U := P.fan T X e (G.edge e).1
  let V := P.fan T X e (G.edge e).2
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  have leaf : ∀ K ∈ U ∪ V, P.LeafOn T e K := by
    intro K hk
    rcases mem_union.mp hk with h|h
    · exact ((fan_from (G.links_edge e)).mp h).1
    · exact ((fan_from (G.links_edge e).symm).mp h).1
  have left : pieceCount G T e (P.decodeBook T e X) (G.edge e).1 = U.card + (X e).toNat := by
    simp [pieceCount,decodeBook,U,hu,countAt,arm,(G.ordered e).ne.symm,add_comm]
  have right : pieceCount G T e (P.decodeBook T e X) (G.edge e).2 = V.card + (X e).toNat := by
    simp [pieceCount,decodeBook,V,hv,countAt,arm,(G.ordered e).ne,add_comm]
  have one (A : Finset G.Page) (sub : A ⊆ U ∪ V) (i : Fin n) :
      (A.filter fun K => tipId e K = i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro K hk L hl
    obtain ⟨ak,ke⟩ := mem_filter.mp hk
    obtain ⟨al,le⟩ := mem_filter.mp hl
    exact (leaf K (sub ak)).unique_tip (leaf L (sub al)) (ke.trans le.symm)
  have degree (i : Fin n) : H.degree (X ∘ edge) i ≤ 2 ↔
      pieceCount G T e (P.decodeBook T e X) i ≤ 2 := by
    rw [R.piece_degree l ev he C X i]
    exact_mod_cast Iff.rfl
  constructor
  · intro cap
    exact ⟨leaf,left ▸ (degree _).mp (cap (G.edge e).1),right ▸ (degree _).mp (cap (G.edge e).2)⟩
  rintro ⟨_,cu,cv⟩ i
  apply (degree i).mpr
  by_cases ui : (G.edge e).1 = i
  · rw [← ui,left]
    exact cu
  by_cases vi : (G.edge e).2 = i
  · rw [← vi,right]
    exact cv
  by_cases hi : i ∈ T
  · simp [pieceCount,hi,arm,countAt,ui,vi]
  rw [pieceCount,ite_eq_right hi,tips]
  exact Nat.add_le_add (one U subset_union_left i) (one V subset_union_right i)

end TriangleFree.Forest.Model
