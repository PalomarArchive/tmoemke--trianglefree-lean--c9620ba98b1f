-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadBase

@[expose] public section

/-! Triangles through one vertex that share a second vertex belong
to the same component. Each new component therefore consumes at least
two new neighbors but contributes at most 54 vertices outside the star. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m}

theorem Visible.Reach.component_subset {α : Type*} [DecidableEq α] [Fintype α]
    {R : α → α → Prop} {A B : Finset α} (ab : Reach R A B) :
    component R B ⊆ component R A := by
  intro x hx
  obtain ⟨C,⟨k,T,t⟩,xc⟩ := (mem_filter.mp hx).2
  have move (i : ℕ) (hi : i ≤ k) : Reach R A (T i) := by
    induction i with
    | zero => rwa [t.src]
    | succ i ih => exact (ih (by omega)).step (t.all _ hi) (t.next _ hi)
  exact mem_filter.mpr ⟨mem_univ _,C,t.dst ▸ move k le_rfl,xc⟩

theorem Short.around_bound (h : G.Short M N) (hm : G.Feasible M) (hn : G.Feasible N)
    (v : Fin n) : (G.around M N v).card ≤ 113 := by
  let D := G.nearby M N v
  let B := insert v D
  let F := G.through M N v
  let C := component (G.unionAdj M N)
  let W := fun A : Finset (Fin n) => A.erase v
  have small : D.card ≤ 4 :=
    (union_card (G.paint_good hm) (G.paint_good hn) v D
      (fun _ hx => G.mem_nearby.mp hx)).2
  have inside (A) (ha : A ∈ F) : W A ⊆ D := by
    obtain ⟨t,hv⟩ := G.mem_through.mp ha
    intro x hx
    obtain ⟨ne,ax⟩ := mem_erase.mp hx
    exact G.mem_nearby.mpr (t.sub hv ax ne.symm)
  have bound (S : Finset (Finset (Fin n))) (sub : S ⊆ F) :
      (B ∪ S.biUnion C).card ≤ B.card + 27 * (S.biUnion W).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert A S _ ih =>
      obtain ⟨ha,ss⟩ := insert_subset_iff.mp sub
      obtain ⟨ta,va⟩ := G.mem_through.mp ha
      specialize ih ss
      rw [biUnion_insert,biUnion_insert,union_left_comm]
      by_cases dis : Disjoint (W A) (S.biUnion W)
      · have cover : A ⊆ C A ∩ (B ∪ S.biUnion C) := by
          intro x ax
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,A,ta.refl,ax⟩,mem_union_left _ ?_⟩
          by_cases eq : x = v
          · exact mem_insert.mpr (.inl eq)
          exact mem_insert.mpr (.inr (inside A ha (mem_erase.mpr ⟨eq,ax⟩)))
        have big := card_le_card cover
        have size : (C A).card ≤ 57 := h.bound hm hn ta
        have account := card_union_add_card_inter (C A) (B ∪ S.biUnion C)
        have two : (W A).card = 2 := by rw [show W A = A.erase v from rfl,card_erase_of_mem va,ta.1]
        rw [card_union_of_disjoint dis,two]
        have := ta.1
        omega
      obtain ⟨x,ax,xs⟩ := not_disjoint_iff.mp dis
      obtain ⟨J,hj,jx⟩ := mem_biUnion.mp xs
      obtain ⟨tj,vj⟩ := G.mem_through.mp (ss hj)
      have pair : ({x,v} : Finset (Fin n)) ⊆ J ∩ A := by
        exact insert_subset (mem_inter.mpr ⟨mem_of_mem_erase jx,mem_of_mem_erase ax⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨vj,va⟩))
      have link := tj.refl.step ta ((card_pair (ne_of_mem_erase ax)).ge.trans (card_le_card pair))
      have incl : C A ⊆ B ∪ S.biUnion C := fun _ hx =>
        mem_union_right _ (mem_biUnion.mpr ⟨J,hj,link.component_subset hx⟩)
      rw [union_eq_right.mpr incl]
      exact ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card subset_union_right)) _)
  have used : F.biUnion W ⊆ D := by
    intro x hx
    obtain ⟨A,ha,ax⟩ := mem_biUnion.mp hx
    exact inside A ha ax
  rw [around,← insert_union]
  apply (bound F (Subset.refl _)).trans
  have star : B.card ≤ D.card + 1 := card_insert_le _ _
  have := card_le_card used
  omega

end TriangleFree.Graph
