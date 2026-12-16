-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase

@[expose] public section

/-!
The degree count in an exclusive triangle family. A nonisolated vertex
of degree below four is either a tip or has three neighbors. In the
latter case two incident edges have one color and the third the other.
-/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}
    {x y a b c : α}

theorem Proper.core_triangle (p : Proper P F) (e : Edge F x y) :
    ∃ z, {x,y,z} ∈ F := by
  obtain ⟨ne,A,h,u,v⟩ := e
  have m : y ∈ A.erase x := mem_erase.mpr ⟨ne.symm,v⟩
  have one : ((A.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem m,card_erase_of_mem u,p.size A h]
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  exact ⟨z,by rw [← hz,insert_erase m,insert_erase u]; exact h⟩

theorem Proper.core_degree (p : Proper P F) (x : α) (S : Finset α)
    (edges : ∀ y ∈ S, Edge F x y) : S.card ≤ 4 := by
  have small (k : Bool) : (S.filter fun y => P x y = k).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
    obtain ⟨ma,ea⟩ := mem_filter.mp ha
    obtain ⟨mb,eb⟩ := mem_filter.mp hb
    obtain ⟨mc,ec⟩ := mem_filter.mp hc
    exact p.cap x a b c (edges _ ma) (edges _ mb) (edges _ mc) ab ac bc
      (ea.trans eb.symm) (ea.trans ec.symm)
  have both := card_filter_add_card_filter_not (s := S) (fun y => P x y = true)
  simp only [Bool.not_eq_true] at both
  have := small true
  have := small false
  omega

theorem Proper.core_colors (p : Proper P F) (hx : Edge F x a)
    (hy : Edge F x b) (hz : Edge F x c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ i j k, ({i,j,k} : Finset α) = {a,b,c} ∧ P x i = P x j ∧ P x i ≠ P x k := by
  by_cases e : P x a = P x b
  · exact ⟨a,b,c,rfl,e,p.cap _ _ _ _ hx hy hz ab ac bc e⟩
  by_cases f : P x a = P x c
  · exact ⟨a,c,b,by rw [pair_comm c b],f,e⟩
  have g : P x b = P x c := by
    cases t : P x a <;> cases u : P x b <;> cases v : P x c <;> simp_all
  exact ⟨b,c,a,by rw [pair_comm c a,insert_comm b a],g,Ne.symm e⟩

theorem Proper.core_three [Fintype α] (p : Proper P F)
    (no_tip : ∀ ⦃x a b⦄, {x,a,b} ∈ F → (∀ y, Edge F x y → y=a ∨ y=b) → False)
    (e : Edge F x y) (small : (univ.filter (Edge F x)).card ≠ 4) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Edge F x i ∧ Edge F x j ∧ Edge F x k ∧
      (∀ w, Edge F x w → w = i ∨ w = j ∨ w = k) ∧ P x i = P x j ∧ P x i ≠ P x k := by
  let S := univ.filter (Edge F x)
  have mem (w) : w ∈ S ↔ Edge F x w := by simp [S]
  have upper := p.core_degree x S (fun w h => (mem w).mp h)
  have lower : 2 < S.card := by
    by_contra! le
    obtain ⟨z,t⟩ := p.core_triangle e
    obtain ⟨_,u,v⟩ := p.edges t
    have eq : ({y,z} : Finset α) = S := eq_of_subset_of_card_le
      (insert_subset ((mem y).mpr e) (singleton_subset_iff.mpr ((mem z).mpr u))) (by rw [card_pair v.1]; exact le)
    exact no_tip t (fun w h => by simpa [← eq] using (show w ∈ S from (mem w).mpr h))
  have card : S.card = 3 := by change S.card ≠ 4 at small; omega
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp card
  obtain ⟨i,j,k,perm,col,ne⟩ := p.core_colors
    ((mem a).mp (by simp [eq])) ((mem b).mp (by simp [eq])) ((mem c).mp (by simp [eq]))
    ab ac bc
  have order := eq.trans perm.symm
  have count : ({i,j,k} : Finset α).card = 3 := by rw [← order,card]
  have ij : i ≠ j := by
    rintro rfl
    rw [insert_idem] at count
    exact (show 3 ≤ 2 from count ▸ card_le_two).not_gt (by decide)
  have ik : i ≠ k := fun h => ne (by rw [h])
  have jk : j ≠ k := fun h => ne (col.trans (by rw [h]))
  refine ⟨i,j,k,ij,ik,jk,(mem i).mp (by simp [order]),(mem j).mp (by simp [order]),
    (mem k).mp (by simp [order]),?_,col,ne⟩
  intro w h
  have m := (mem w).mpr h
  simpa only [order,mem_insert,mem_singleton] using m

end TriangleFree.Turn
