-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnViewPage
public import TriangleFree.BookColor

@[expose] public section

namespace TriangleFree.Graph
open Visible Query Finset Forest.Model
open scoped Classical
variable {n m k : ℕ} (G : Graph n k) {H : Graph n m} {ι : Fin m → Fin k}
    {X : Word k} {x : Transcript n k} {v u : Fin n} {W : TurnKey n k}

/-- A page survives renumbering as the set of its three original
edges. Every endpoint has the very same component key. -/
theorem mark_view_seed (same : ∀ i, H.edge i = G.edge (ι i)) (K : H.Page)
    (vis : ∀ i ∈ K.val, Forest.Model.tint (X ∘ ι) (reported x ∘ ι) i = true) :
    ∃ W : TurnKey n k, (∀ i ∈ K.val, ι i ∈ W.1) ∧ ∀ i ∈ K.val,
      W ∈ G.views X x (H.edge i).1 ∧ W ∈ G.views X x (H.edge i).2 := by
  have page : ∃ P : G.Page, P.val = K.val.image ι := by
    obtain ⟨i,j,r,t,eq⟩ := K.property
    have old : G.Triangle (ι i) (ι j) (ι r) := by
      simpa only [Triangle,same] using t
    exact ⟨⟨K.val.image ι,ι i,ι j,ι r,old,by rw [eq,image_insert,image_insert,image_singleton]⟩,rfl⟩
  obtain ⟨P,hP⟩ := page
  have see (i) (hi : i ∈ P.val) : X i = true ∨ reported x i = true := by
    rw [hP] at hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact Bool.or_eq_true_iff.mp (vis _ ha)
  obtain ⟨W,sub,ends⟩ := G.page_view P see
  have mem (i) (hi : i ∈ K.val) : ι i ∈ P.val := by rw [hP]; exact mem_image_of_mem ι hi
  refine ⟨W,fun i hi => sub (mem i hi),?_⟩
  intro i hi
  rw [same]
  exact ends _ (mem i hi)

/-- Entering through any one edge recovers the full page, including
when the reader was seeded at a different vertex of the component. -/
theorem mark_view_closed (same : ∀ i, H.edge i = G.edge (ι i)) (hW : W ∈ G.views X x v)
    (K : H.Page) (vis : ∀ i ∈ K.val, Forest.Model.tint (X ∘ ι) (reported x ∘ ι) i = true)
    (hit : ∃ i ∈ K.val, ι i ∈ W.1) : ∀ i ∈ K.val, ι i ∈ W.1 := by
  obtain ⟨i,hi,inside⟩ := hit
  obtain ⟨V,sub,ends⟩ := G.mark_view_seed same K vis
  have both := (ends i hi).1
  rw [same] at both
  have eq := G.views_unique (G.views_both hW inside).1 both inside (sub i hi)
  exact eq.symm ▸ sub

theorem mark_view_tint (hW : W ∈ G.views X x v) (K : H.Page)
    (sub : ∀ i ∈ K.val, ι i ∈ W.1) :
    ∀ i ∈ K.val, Forest.Model.tint (X ∘ ι) (reported x ∘ ι) i = true := by
  intro i hi
  obtain ⟨_,t,h,j,_⟩ := G.views_witness hW (sub i hi)
  have on := t.sub h j (G.ordered _).ne
  rw [unionAdj,G.paint_edge,G.paint_edge] at on
  exact Bool.or_eq_true_iff.mpr on

theorem mark_view_local (ok : G.starOK x) (hW : W ∈ G.views X x v) (K : H.Page)
    (sub : ∀ i ∈ K.val, ι i ∈ W.1) :
    ∀ i ∈ K.val, Forest.Model.tint (X ∘ ι) (reported W.2 ∘ ι) i = true := by
  intro i hi
  have vis := G.mark_view_tint hW K sub i hi
  simp only [Forest.Model.tint,Function.comp_apply,G.view_report ok hW (sub i hi)]
  exact vis

end TriangleFree.Graph
