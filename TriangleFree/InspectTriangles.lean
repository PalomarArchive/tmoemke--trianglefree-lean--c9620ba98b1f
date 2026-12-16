-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarVisible

@[expose] public section

/-! Generate candidates by three vertex indices. The definition of
`Visible.Tri` quantifies over sets, but no powerset is required here. -/
namespace TriangleFree.Graph
open Finset Visible
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {x y : Fin n} {A : Finset (Fin n)}

def checkAdj (M N : Word m) (x y : Fin n) : Bool := G.paint M x y || G.paint N x y

theorem checkAdj_iff : G.checkAdj M N x y = true ↔ G.unionAdj M N x y :=
  Bool.or_eq_true_iff

def checkTriangles (M N : Word m) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
    let x := t.1
    let y := t.2.1
    let z := t.2.2
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.checkAdj M N x y = true ∧
      G.checkAdj M N x z = true ∧ G.checkAdj M N y z = true).image fun t => {t.1,t.2.1,t.2.2}

theorem mem_checkTriangles :
    A ∈ G.checkTriangles M N ↔ Tri (G.unionAdj M N) A := by
  simp only [checkTriangles,mem_image,mem_filter,mem_univ,true_and,checkAdj_iff]
  constructor
  · rintro ⟨⟨x,y,z⟩,⟨xy,xz,yz,a,b,c⟩,rfl⟩
    change x ≠ y at xy
    change x ≠ z at xz
    change y ≠ z at yz
    have rev {u v} (h : G.unionAdj M N u v) : G.unionAdj M N v u := by
      rwa [unionAdj,G.paint_symm M,G.paint_symm N]
    have a' := rev a
    have b' := rev b
    have c' := rev c
    refine ⟨card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩,?_⟩
    intro i hi j hj ne
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | contradiction | assumption
  intro t
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp t.1
  have a : x ∈ ({x,y,z} : Finset (Fin n)) := by simp
  have b : y ∈ ({x,y,z} : Finset (Fin n)) := by simp
  have c : z ∈ ({x,y,z} : Finset (Fin n)) := by simp
  exact ⟨(x,y,z),⟨xy,xz,yz,t.sub a b xy,t.sub a c xz,t.sub b c yz⟩,rfl⟩

theorem checkTriangles_card (M N : Word m) : (G.checkTriangles M N).card ≤ n^3 := by
  unfold checkTriangles
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

end TriangleFree.Graph
