-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftFacesBase

@[expose] public section

/-! The vertex triple determines the entire numbered page, in either
orientation of every side. -/
namespace TriangleFree.Graph.Page
open Finset Visible
variable {n m : ℕ} {G : Graph n m} (K : G.Page)

theorem sites_data :
    ∃ a b c, K.sites = {a,b,c} ∧ ∃ i j k, K.val = {i,j,k} ∧
      G.Links i a b ∧ G.Links j a c ∧ G.Links k b c := by
  obtain ⟨i,j,k,⟨hij,hik,hjk⟩,eq⟩ := K.property
  have hj : G.Links j (G.edge i).1 (G.edge j).2 := hij.symm ▸ G.links_edge j
  have hk : G.Links k (G.edge i).2 (G.edge j).2 := by rw [hik,hjk]; exact G.links_edge k
  refine ⟨_,_,_,?_,i,j,k,eq,G.links_edge i,hj,hk⟩
  rw [sites,eq,biUnion_insert,biUnion_insert,singleton_biUnion]
  ext u
  simp only [mem_union,mem_insert,mem_singleton,hij,hik,hjk]
  tauto

theorem sites_card : K.sites.card = 3 := by
  obtain ⟨a,b,c,eq,i,j,k,_,p,q,r⟩ := K.sites_data
  simp [eq,p.ne,q.ne,r.ne]

theorem sites_link {x y : Fin n} (a : x ∈ K.sites) (b : y ∈ K.sites) (ne : x ≠ y) :
    ∃ e ∈ K.val, G.Links e x y := by
  obtain ⟨u,v,w,eq,i,j,k,edges,p,q,r⟩ := K.sites_data
  have hi : i ∈ K.val := by simp [edges]
  have hj : j ∈ K.val := by simp [edges]
  have hk : k ∈ K.val := by simp [edges]
  simp only [eq,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact ⟨_,hi,p⟩
  · exact ⟨_,hj,q⟩
  · exact ⟨_,hi,p.symm⟩
  · exact (ne rfl).elim
  · exact ⟨_,hk,r⟩
  · exact ⟨_,hj,q.symm⟩
  · exact ⟨_,hk,r.symm⟩
  · exact (ne rfl).elim

theorem sites_edge (e : Fin m) :
    e ∈ K.val ↔ (G.edge e).1 ∈ K.sites ∧ (G.edge e).2 ∈ K.sites := by
  refine ⟨K.sites_of_mem,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨i,h,l⟩ := K.sites_link a b (G.ordered e).ne
  rwa [← l.unique (G.links_edge e)]

theorem sites_tri {X Y : Word m} (present : ∀ e ∈ K.val, X e = true ∨ Y e = true) :
    Tri (G.unionAdj X Y) K.sites := by
  refine ⟨K.sites_card,?_⟩
  intro x hx y hy ne
  obtain ⟨i,hi,l⟩ := K.sites_link hx hy ne
  rw [unionAdj,l.paint,l.paint]
  exact present i hi

theorem sites_safe {X : Word m} (no : ¬∀ e ∈ K.val, X e = true)
    {x y z : Fin n} (eq : K.sites = {x,y,z}) :
    G.paint X x y = true → G.paint X x z = true → G.paint X y z = true → False := by
  intro xy xz yz
  have all (u v : Fin n) (hu : u ∈ K.sites) (hv : v ∈ K.sites) (ne : u ≠ v) :
      G.paint X u v = true := by
    simp only [eq,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | rwa [paint_symm]
  apply no
  intro e he
  obtain ⟨a,b⟩ := K.sites_of_mem he
  rw [← G.paint_edge X e]
  exact all _ _ a b (G.ordered e).ne

end TriangleFree.Graph.Page
