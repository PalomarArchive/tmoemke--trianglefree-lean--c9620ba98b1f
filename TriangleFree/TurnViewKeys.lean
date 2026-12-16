-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnView

@[expose] public section

/-! Any visible edge selects exactly one key at both endpoints.
Taking a finite image removes all dependence on the seed triangle. -/
namespace TriangleFree.Graph
open Visible Query Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M : Word m} {v u : Fin n} {i : Fin m}
    {x y z : Transcript n m} {A B U V : Finset (Fin n)}

noncomputable def views (G : Graph n m) (M : Word m) (x : Transcript n m) (v : Fin n) :=
  (G.through M (reported x) v).image fun A => G.view M A x

theorem Completed.views_eq (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) :
    G.views M x v = G.views M z v := by
  unfold views
  rw [← c.through_eq ok hv]
  exact image_congr (fun _ ha => c.view_eq ok hv ha)

variable (G) {K L : Finset (Fin m) × Transcript n m}

theorem view_reach (h : Reach (G.unionAdj M (reported x)) A B) :
    G.view M A x = G.view M B x := by
  let R := G.unionAdj M (reported x)
  have ba : Reach R B A := h.propagate.mpr h.end_tri.refl
  have same : Reach R A = Reach R B := by
    funext C
    exact propext ⟨fun g => g.propagate.mp ba,fun g => g.propagate.mp h⟩
  apply Prod.ext
  · change G.sector R A = G.sector R B
    apply filter_congr
    intro i _
    simp only [Link,same]
  change G.excerpt M A x = G.excerpt M B x
  have vertices : component R A = component R B := by simp only [component,same]
  exact congrArg (fun S : Finset (Fin n) => x.filter fun p => p.1 ∈ S) vertices

theorem views_witness (hK : K ∈ G.views M x v) (hi : i ∈ K.1) :
    ∃ B, Tri (G.unionAdj M (reported x)) B ∧ (G.edge i).1 ∈ B ∧
      (G.edge i).2 ∈ B ∧ G.view M B x = K := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp hK
  obtain ⟨_,B,h,hu,hv⟩ := (mem_filter.mp hi).2
  exact ⟨B,h.end_tri,hu,hv,(G.view_reach h).symm⟩

theorem views_unique (hK : K ∈ G.views M x v) (hL : L ∈ G.views M x v)
    (hi : i ∈ K.1) (hj : i ∈ L.1) : K = L := by
  obtain ⟨B,t,hb,kb,ek⟩ := G.views_witness hK hi
  obtain ⟨C,u,hc,kc,el⟩ := G.views_witness hL hj
  have sub : ({(G.edge i).1,(G.edge i).2} : Finset (Fin n)) ⊆ B ∩ C := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> exact mem_inter.mpr ⟨by assumption,by assumption⟩
  have two : 2 ≤ (B ∩ C).card := by simpa [(G.ordered i).ne] using card_le_card sub
  exact ek.symm.trans ((G.view_reach (t.refl.step u two)).trans el)

theorem views_both (hK : K ∈ G.views M x v) (hi : i ∈ K.1) :
    K ∈ G.views M x (G.edge i).1 ∧ K ∈ G.views M x (G.edge i).2 := by
  obtain ⟨B,t,hb,kb,ek⟩ := G.views_witness hK hi
  exact ⟨mem_image.mpr ⟨B,G.mem_through.mpr ⟨t,hb⟩,ek⟩,
    mem_image.mpr ⟨B,G.mem_through.mpr ⟨t,kb⟩,ek⟩⟩

theorem views_other (hK : K ∈ G.views M x (G.edge i).1) (hi : i ∈ K.1) :
    K ∈ G.views M x (G.edge i).2 := (G.views_both hK hi).2

theorem views_other_rev (hK : K ∈ G.views M x (G.edge i).2) (hi : i ∈ K.1) :
    K ∈ G.views M x (G.edge i).1 := (G.views_both hK hi).1

end TriangleFree.Graph
