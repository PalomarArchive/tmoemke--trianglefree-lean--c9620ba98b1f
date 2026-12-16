-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectShort

@[expose] public section

/-! At a first step each of three sides can lead to at most one
other triangle. Subsequently the entering side cannot be reused. -/
namespace TriangleFree.Graph
open Finset Visible
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {k : ℕ}
    {A B C : Finset (Fin n)} {L : List (Finset (Fin n))} {x y : Fin n}

theorem third_tip (tri : Tri (G.unionAdj M N) A) (xy : x ≠ y) (sub : {x,y} ⊆ A) :
    ∃ z ∈ G.tips M N x y, A = insert z {x,y} := by
  classical
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (A \ {x,y}).card = 1 by
    rw [card_sdiff_of_subset sub,tri.1,card_pair xy])
  have out := (mem_sdiff.mp (show z ∈ A \ {x,y} by rw [hz]; exact mem_singleton_self _))
  have ne : x ≠ z ∧ y ≠ z := by
    constructor
    · rintro rfl; exact out.2 (mem_insert_self ..)
    rintro rfl; exact out.2 (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨z,mem_filter.mpr ⟨mem_univ _,tri.sub (sub (mem_insert_self ..)) out.1 ne.1,
    tri.sub (sub (mem_insert_of_mem (mem_singleton_self _))) out.1 ne.2⟩,?_⟩
  have eq := sdiff_union_of_subset sub
  rw [hz,singleton_union] at eq
  exact eq.symm

theorem same_side (branch : G.checkBranches M N = true)
    (b : Tri (G.unionAdj M N) B) (a : Tri (G.unionAdj M N) A)
    (c : Tri (G.unionAdj M N) C) (side : (A ∩ B).card = 2)
    (eq : A ∩ B = C ∩ B) : A = C := by
  obtain ⟨x,y,xy,h⟩ := card_eq_two.mp side
  have sb : {x,y} ⊆ B := h ▸ inter_subset_right
  have sa : {x,y} ⊆ A := h ▸ inter_subset_left
  have sc : {x,y} ⊆ C := (eq.symm.trans h) ▸ inter_subset_left
  have cap := G.checkBranches_iff.mp branch x y
    (b.sub (sb (mem_insert_self ..)) (sb (mem_insert_of_mem (mem_singleton_self _))) xy)
  obtain ⟨z,hz,Az⟩ := G.third_tip a xy sa
  obtain ⟨p,hp,Bp⟩ := G.third_tip b xy sb
  obtain ⟨q,hq,Cq⟩ := G.third_tip c xy sc
  by_contra diff
  have neq : A ≠ B := by
    rintro rfl
    rw [inter_self,a.1] at side
    contradiction
  have neq' : C ≠ B := by
    rintro rfl
    rw [eq,inter_self,c.1] at side
    contradiction
  have card : ({z,p,q} : Finset (Fin n)).card = 3 := by
    rw [card_eq_three]
    refine ⟨z,p,q,?_,?_,?_,rfl⟩
    · rintro rfl; exact neq (Az.trans Bp.symm)
    · rintro rfl; exact diff (Az.trans Cq.symm)
    rintro rfl; exact neq' (Cq.trans Bp.symm)
  have sub : {z,p,q} ⊆ G.tips M N x y := by
    simp [insert_subset_iff,hz,hp,hq]
  have count := card_le_card sub
  omega

theorem chainHeads_side (h : A ∈ G.chainHeads M N (B :: L)) :
    Tri (G.unionAdj M N) A ∧ (A ∩ B).card = 2 ∧ ∀ C ∈ L, (A ∩ C).card ≤ 1 := by
  simpa only [chainHeads,mem_filter,mem_checkTriangles,fitsChain,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] using h

theorem chainHeads_inj (branch : G.checkBranches M N = true) (b : Tri (G.unionAdj M N) B) :
    Set.InjOn (· ∩ B) (G.chainHeads M N (B :: L)) := by
  intro A ha C hc eq
  exact G.same_side branch b (G.chainHeads_side ha).1 (G.chainHeads_side hc).1
    (G.chainHeads_side ha).2.1 eq

theorem chainHeads_three (branch : G.checkBranches M N = true) (b : Tri (G.unionAdj M N) B) :
    (G.chainHeads M N (B :: L)).card ≤ 3 := by
  refine le_trans (b := (B.powersetCard 2).card) ?_ ?_
  · refine card_le_card_of_injOn (· ∩ B) ?_ (G.chainHeads_inj branch b)
    intro A ha
    exact mem_powersetCard.mpr ⟨inter_subset_right,(G.chainHeads_side ha).2.1⟩
  rw [card_powersetCard,b.1]
  decide

theorem chainHeads_two (branch : G.checkBranches M N = true) (b : Tri (G.unionAdj M N) B)
    (next : (B ∩ C).card = 2) : (G.chainHeads M N (B :: C :: L)).card ≤ 2 := by
  refine le_trans (b := ((B.powersetCard 2).erase (B ∩ C)).card) ?_ ?_
  · refine card_le_card_of_injOn (· ∩ B) ?_ (G.chainHeads_inj branch b)
    intro A ha
    obtain ⟨_,side,far⟩ := G.chainHeads_side ha
    refine mem_erase.mpr ⟨?_,mem_powersetCard.mpr ⟨inter_subset_right,side⟩⟩
    intro eq
    have sub : B ∩ C ⊆ A ∩ C := subset_inter
      (show B ∩ C ⊆ A by rw [← eq]; exact inter_subset_left) inter_subset_right
    have size := (card_le_card sub).trans (far C (List.mem_cons_self ..))
    omega
  rw [card_erase_of_mem (mem_powersetCard.mpr ⟨inter_subset_left,next⟩),card_powersetCard,b.1]
  decide

end TriangleFree.Graph
