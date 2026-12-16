-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCoreBase

@[expose] public section

/-!
Two triangles on xc. A further link between their tips gives a complete
four-vertex graph. Otherwise, a second triangle on each of ac and bc
gives a four-wheel. The center cannot have two different fourth neighbors.
-/
namespace TriangleFree.Turn
open Finset Graph.Visible
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}
    {x a b c d : α}

def CoreRim (F : Family α) : Prop :=
  ∃ (x : α) (N : Finset α), (∀ y ∈ N, Edge F x y) ∧ 3 ≤ N.card ∧
    2 * N.card ≤ mass (Edge F) N N ∧ ∃ a ∈ N, ∃ b ∈ N, {x,a,b} ∈ F

theorem rim_pair {N : Finset α} (ha : a ∈ N) (hb : b ∈ N) (ab : a ≠ b)
    (ea : Edge F x a) (eb : Edge F x b) :
    ∃ U : Finset α, 2 ≤ U.card ∧ U ⊆ N ∧ ∀ y ∈ U, Edge F x y := by
  refine ⟨{a,b},(card_pair ab).ge,insert_subset ha (singleton_subset_iff.mpr hb),?_⟩
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl <;> assumption

theorem Proper.core_K4 (p : Proper P F) (ta : {x,c,a} ∈ F) (tb : {x,c,b} ∈ F)
    (ab : Edge F a b) : CoreRim F := by
  obtain ⟨xc,xa,ca⟩ := p.edges ta
  obtain ⟨_,xb,cb⟩ := p.edges tb
  refine ⟨c,{x,a,b},?_,?_,Joined.mass_le ?_,x,by simp,a,by simp,by rw [insert_comm]; exact ta⟩
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact xc.symm
    · exact ca
    · exact cb
  · simp [xa.1,xb.1,ab.1]
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact rim_pair (by simp) (by simp) ab.1 xa xb
    · exact rim_pair (by simp) (by simp) xb.1 xa.symm ab
    · exact rim_pair (by simp) (by simp) xa.1 xb.symm ab.symm

theorem Proper.core_wheel (p : Proper P F) (ta : {x,c,a} ∈ F) (tb : {x,c,b} ∈ F)
    (ne : a ≠ b) (other : d ≠ x) (ca' : Edge F c d) (ad : Edge F a d) (bd : Edge F b d) :
    CoreRim F := by
  obtain ⟨xc,xa,ca⟩ := p.edges ta
  obtain ⟨_,xb,cb⟩ := p.edges tb
  refine ⟨c,{d,x,a,b},?_,?_,Joined.mass_le ?_,x,by simp,a,by simp,by rw [insert_comm]; exact ta⟩
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact ca'
    · exact xc.symm
    · exact ca
    · exact cb
  · simp [xa.1,xb.1,ne,other,ad.1.symm,bd.1.symm]
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact rim_pair (by simp) (by simp) ne ad.symm bd.symm
    · exact rim_pair (by simp) (by simp) ne xa xb
    · exact rim_pair (by simp) (by simp) other ad xa.symm
    · exact rim_pair (by simp) (by simp) other bd xb.symm

theorem Proper.core_fourth (p : Proper P F) (ta : {x,c,a} ∈ F) (tb : {x,c,b} ∈ F)
    (ne : a ≠ b) (no : ¬ Edge F a b)
    (a' : ∃ d, d ≠ x ∧ Edge F c d ∧ Edge F a d)
    (b' : ∃ d, d ≠ x ∧ Edge F c d ∧ Edge F b d) : CoreRim F := by
  obtain ⟨d,dx,cd,ad⟩ := a'
  obtain ⟨e,ex,ce,be⟩ := b'
  obtain ⟨xc,xa,ca⟩ := p.edges ta
  obtain ⟨_,xb,cb⟩ := p.edges tb
  have db : d ≠ b := fun h => no (h ▸ ad)
  have ea : e ≠ a := fun h => no (h ▸ be.symm)
  have eq : e = d := by
    by_contra neq
    have le := p.core_degree c {e,d,x,a,b} (by
      intro y h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · exact ce
      · exact cd
      · exact xc.symm
      · exact ca
      · exact cb)
    simp [neq,ex,ea,be.1.symm,dx,ad.1.symm,db,xa.1,xb.1,ne] at le
  exact p.core_wheel ta tb ne dx cd ad (eq ▸ be)

end TriangleFree.Turn
