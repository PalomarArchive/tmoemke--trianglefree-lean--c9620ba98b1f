-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookStage

@[expose] public section

/-! Deleting any set of edges preserves all vertices. The retained
edges can be renumbered, and the remaining triangles correspond
bijectively to the old triangles disjoint from the deleted edges. -/
namespace TriangleFree.Graph
open Finset
variable {n m k : ℕ}

structure Cut (G : Graph n m) (F : Finset (Fin m)) (H : Graph n k)
    (edge : Fin k → Fin m) (page : H.Page → G.Page) : Prop where
  inj : Function.Injective edge
  outside : ∀ i, edge i ∉ F
  onto : ∀ e ∉ F, ∃ i, edge i = e
  same : ∀ i, H.edge i = G.edge (edge i)
  distinct : Function.Injective page
  edges : ∀ L, (page L).val = L.val.image edge
  surj : ∀ K : G.Page, Disjoint K.val F → ∃ L, page L = K

theorem cut (G : Graph n m) (F : Finset (Fin m)) :
    ∃ (k : ℕ) (H : Graph n k) (edge : Fin k → Fin m) (page : H.Page → G.Page),
      G.Cut F H edge page := by
  let A := univ \ F
  let edge : Fin A.card → Fin m := fun i => (A.equivFin.symm i).val
  have inj : Function.Injective edge := Subtype.val_injective.comp A.equivFin.symm.injective
  have outside (i) : edge i ∉ F := (mem_sdiff.mp (A.equivFin.symm i).property).2
  have onto (e) (he : e ∉ F) : ∃ i, edge i = e := by
    let x : A := ⟨e,mem_sdiff.mpr ⟨mem_univ _,he⟩⟩
    exact ⟨A.equivFin x,by simp [edge,x]⟩
  let H : Graph n A.card := ⟨G.edge ∘ edge,fun i => G.ordered (edge i),G.simple.comp inj⟩
  have transport (L : H.Page) : ∃ i j k, G.Triangle i j k ∧ L.val.image edge = {i,j,k} := by
    obtain ⟨i,j,k,tri,eq⟩ := L.property
    exact ⟨edge i,edge j,edge k,tri,by simp [eq]⟩
  let page : H.Page → G.Page := fun L => ⟨L.val.image edge,transport L⟩
  refine ⟨A.card,H,edge,page,inj,outside,onto,fun _ => rfl,?_,fun _ => rfl,?_⟩
  · intro K L eq
    exact Subtype.ext (image_injective inj (congrArg Subtype.val eq))
  intro K disj
  obtain ⟨i,j,k,tri,eq⟩ := K.property
  have lift (e) (mem : e ∈ K.val) := onto e (disjoint_left.mp disj mem)
  obtain ⟨a,ha⟩ := lift i (by simp [eq])
  obtain ⟨b,hb⟩ := lift j (by simp [eq])
  obtain ⟨c,hc⟩ := lift k (by simp [eq])
  have ht : H.Triangle a b c := by
    change G.Triangle (edge a) (edge b) (edge c)
    rwa [ha,hb,hc]
  refine ⟨⟨{a,b,c},a,b,c,ht,rfl⟩,Subtype.ext ?_⟩
  change ({a,b,c} : Finset _).image edge = K.val
  simp [eq,ha,hb,hc]

end TriangleFree.Graph
