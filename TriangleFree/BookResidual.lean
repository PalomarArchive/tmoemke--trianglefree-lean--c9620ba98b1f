-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookRestrict
public import TriangleFree.BookState

@[expose] public section

/-! Retain precisely the old prescribed pages surviving the edge
deletion. For the forward map, only prohibitions removed by the
replacement are required. For the upper bound, blank extension and
the surviving prohibitions imply all original prohibitions. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k} {β : Type}
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d : Fin m} {K : G.Page}
    {edge : Fin k → Fin m} {page : H.Page → G.Page}

noncomputable def residual (P : Model G β) (page : H.Page → G.Page) : Finset H.Page :=
  univ.filter (fun L => page L ∈ P.T)

theorem residual_mem (P : Model G β) (page : H.Page → G.Page) (L : H.Page) :
    L ∈ P.residual page ↔ page L ∈ P.T := by
  simp [residual]

variable [Fintype β]

theorem Bundle.dropped (h : P.Bundle T K) (C : G.Cut (P.removed T) H edge page) :
    ∀ L ∈ P.residual page, page L ≠ K := by
  intro L _ eq
  obtain ⟨_,e,ek,he⟩ := h
  rw [← eq,C.edges] at ek
  obtain ⟨i,_,rfl⟩ := mem_image.mp ek
  exact C.outside i (mem_removed.mpr (.inl he))

theorem residual_avoid (P : Model G β) (C : G.Cut (P.removed T) H edge page) (X : Word m)
    (drop : ∀ K ∈ P.T, (∀ L ∈ P.residual page, page L ≠ K) → ¬∀ e ∈ K.val, X e = true) :
    P.AvoidBundle T X :=
  fun K h => drop K h.1 (h.dropped C)

theorem residual_extend (P : Model G β) (C : G.Cut (P.removed T) H edge page) (X : Word m)
    (miss : Blank (P.removed T) X) (kept : H.Avoids (P.residual page) (X ∘ edge)) :
    G.Avoids P.T X := by
  intro K hk sel
  have disj : Disjoint K.val (P.removed T) :=
    disjoint_left.mpr fun e he hm => Bool.false_ne_true ((miss e hm).symm.trans (sel e he))
  obtain ⟨L,eq⟩ := C.surj K disj
  subst K
  apply kept L ((P.residual_mem page L).mpr hk)
  intro i hi
  exact sel (edge i) (by rw [C.edges]; exact mem_image_of_mem edge hi)

theorem HubPlan.residual_missing (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (C : G.Cut (P.removed T) H edge page) :
    ∃ K ∈ P.T, ∀ L ∈ P.residual page, page L ≠ K := by
  have he := edge_inside R.edge (P.strong_eligible R.strong) (R.sub R.second) (R.sub R.first)
  obtain ⟨_,_,K,hk,dk,_⟩ := (R.kept l ev he).2.1
  have inBundle : P.Bundle T K := ⟨hk,d,dk,he⟩
  exact ⟨K,hk,inBundle.dropped C⟩

theorem HubPlan.residual_less (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (C : G.Cut (P.removed T) H edge page) :
    (P.residual page).card < P.T.card := by
  obtain ⟨K,hk,out⟩ := R.residual_missing l ev C
  have small : (P.residual page).image page ⊂ P.T := by
    constructor
    · intro M hm
      obtain ⟨L,hl,rfl⟩ := mem_image.mp hm
      exact (P.residual_mem page L).mp hl
    · intro back
      obtain ⟨L,hl,eq⟩ := mem_image.mp (back hk)
      exact out L hl eq
  rw [← card_image_of_injective _ C.distinct]
  exact card_lt_card small

end TriangleFree.Forest.Model
