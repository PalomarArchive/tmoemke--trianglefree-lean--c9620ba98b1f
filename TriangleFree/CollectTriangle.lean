-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectLeaf

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {k : ℕ} {H : Graph n k} {edge : Fin k → Fin m} {page : H.Page → G.Page}

noncomputable def pieceCharge (P : Model G β) (T : Finset (Fin n)) (a b : Fin n) (e : Fin m)
    (page : H.Page → G.Page) (L : H.Page) : ℚ :=
  if page L ∈ P.leaves T e then P.pagePrice a b (page L) else 0

theorem HubPlan.piece_pos (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (page : H.Page → G.Page) (L : H.Page) :
    0 ≤ P.pieceCharge T a b e page L := by
  unfold pieceCharge
  split
  · next h =>
      obtain ⟨hk,_,_,_,_,J⟩ := mem_leaves.mp h
      exact (R.prices l ev he hk J.mem).2.1.le
  exact le_rfl

omit [Fintype β] in
theorem leaf_full :
    K ∈ P.leaves T e ∧ G.Filled K X ↔
      X e = true ∧ K ∈ P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2 := by
  rw [mem_leaves,mem_inter,fan_from (G.links_edge e),fan_from (G.links_edge e).symm]
  constructor
  · rintro ⟨h,full⟩
    obtain ⟨_,_,_,f,g,J⟩ := id h
    exact ⟨full _ J.mem,⟨h,by rw [J.spoke_id]; exact full _ J.turn.mem⟩,
      h,by rw [J.flip.spoke_id]; exact full _ J.swap.mem⟩
  rintro ⟨on,⟨h,hg⟩,_,hf⟩
  refine ⟨h,?_⟩
  obtain ⟨_,_,_,f,g,J⟩ := h
  rw [J.spoke_id] at hg
  rw [J.flip.spoke_id] at hf
  simp [Filled,J.eq,on,hf,hg]

theorem piece_triangle (a b : Fin n) (C : G.Cut (P.ledger T e)ᶜ H edge page) (X : Word m) :
    (∑ L, if H.Filled L (X ∘ edge) then P.pieceCharge T a b e page L else 0) =
      bit (X e) * ∑ K ∈ P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2, P.pagePrice a b K := by
  let F : G.Page → ℚ := fun K => if K ∈ P.leaves T e ∧ G.Filled K X then P.pagePrice a b K else 0
  have eq (L : H.Page) (_ : L ∈ univ) :
      (if H.Filled L (X ∘ edge) then P.pieceCharge T a b e page L else 0) = F (page L) := by
    have same : G.Filled (page L) X ↔ H.Filled L (X ∘ edge) := by
      simp [Filled,C.edges]
    simp only [F,same,pieceCharge]
    split <;> simp_all only [and_true,and_false,ite_false]
  have sub : univ.image page ⊆ univ := subset_univ _
  have ext (K : G.Page) (_ : K ∈ univ) (miss : K ∉ univ.image page) : F K = 0 := by
    have no : K ∉ P.leaves T e := by
      intro hk
      obtain ⟨L,hl⟩ := C.surj K (disjoint_left.mpr fun _ ht =>
        notMem_compl.mpr ((mem_leaves.mp hk).ledger ht))
      exact miss (mem_image.mpr ⟨L,mem_univ _,hl⟩)
    simp [F,no]
  rw [sum_congr rfl eq,← sum_image C.distinct.injOn,sum_subset sub ext]
  cases hx : X e <;> simp [F,leaf_full,hx,bit,-mem_inter]

end TriangleFree.Forest.Model
