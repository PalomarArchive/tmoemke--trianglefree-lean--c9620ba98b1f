-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftDenseBase
public import TriangleFree.ShiftFaces
public import TriangleFree.NetBlocks

@[expose] public section

/-! Edges in the same triangle component select the same region.
An edge outside every triangle forms its own region. -/
namespace TriangleFree.Graph
open Finset Visible
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

noncomputable def zone (X Y : Word m) (e : Fin m) : Finset (Fin m) :=
  if h : ∃ A, Tri (G.unionAdj X Y) A ∧ e ∈ G.area X Y A then
    G.area X Y h.choose
  else {e}

theorem mem_zone (X Y : Word m) (e : Fin m) : e ∈ G.zone X Y e := by
  rw [zone]
  split
  · rename_i h
    exact h.choose_spec.2
  · exact mem_singleton_self e

variable {X Y : Word m} {A : Finset (Fin n)} {e f : Fin m}

theorem zone_eq (t : Tri (G.unionAdj X Y) A) (inArea : e ∈ G.area X Y A) :
    G.zone X Y e = G.area X Y A := by
  have h : ∃ B, Tri (G.unionAdj X Y) B ∧ e ∈ G.area X Y B := ⟨A,t,inArea⟩
  rw [zone,dite_eq_left h]
  have same := Visible.merge_link h.choose_spec.1 t
    (mem_filter.mp h.choose_spec.2).2 (mem_filter.mp inArea).2
  have eq (B : Finset (Fin n)) (k : Link (G.unionAdj X Y) B = Link (G.unionAdj X Y) A) :
      G.area X Y B = G.area X Y A := by
    ext i
    simp only [area,mem_filter,k]
  exact eq _ same

theorem zone_refl (h : f ∈ G.zone X Y e) : G.zone X Y f = G.zone X Y e := by
  by_cases k : ∃ B, Tri (G.unionAdj X Y) B ∧ e ∈ G.area X Y B
  · obtain ⟨B,t,hb⟩ := k
    rw [G.zone_eq t hb] at h ⊢
    exact G.zone_eq t h
  · rw [zone,dite_eq_right k,mem_singleton] at h
    rw [h]

variable {G} (K : G.Page)

theorem Page.in_area (present : ∀ i ∈ K.val, X i = true ∨ Y i = true) :
    K.val ⊆ G.area X Y K.sites := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(G.ordered i).ne,K.sites,
    (K.sites_tri present).refl,K.sites_of_mem hi⟩

theorem Page.reached (present : ∀ i ∈ K.val, X i = true ∨ Y i = true)
    (sub : K.val ⊆ G.area X Y A) : Reach (G.unionAdj X Y) A K.sites := by
  obtain ⟨i,j,k,_,edges⟩ := K.property
  have hi : i ∈ K.val := by simp [edges]
  obtain ⟨ne,B,r,a,b⟩ := (mem_filter.mp (sub hi)).2
  obtain ⟨u,v⟩ := K.sites_of_mem hi
  apply r.step (K.sites_tri present)
  have both : ({(G.edge i).1,(G.edge i).2} : Finset (Fin n)) ⊆ B ∩ K.sites := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_inter.mpr ⟨a,u⟩
    · exact mem_inter.mpr ⟨b,v⟩
  simpa [ne] using card_le_card both

end TriangleFree.Graph
