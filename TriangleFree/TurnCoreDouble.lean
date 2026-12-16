-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCoreBase
public import TriangleFree.TurnConflict

@[expose] public section

/-!
When an edge is the minority edge of two triangles, both triangles
can always be covered at its ends if one end has degree three.
To see this, delete the two requirements. The end of degree three can
cover either one freely. At the other end the central incidence remains
free and at most one of the other two incidences can be used.
-/
namespace TriangleFree.Turn
open Finset
variable {α : Type} [DecidableEq α] {F D : Family α} {P : Paint α}
    {x a b c : α} {r : Plan α}

theorem Bad.core_demand (bad : Bad P F) (ta : {x,c,a} ∈ F) (tb : {x,c,b} ∈ F)
    (ab : a ≠ b) (atC : P c x ≠ P c a) (atX : P x c ≠ P x b)
    (old : Uses P D r) (done : ∀ A ∈ D, Hits r A)
    (sub : D ⊆ F.erase {x,c,a}) (rest : ∀ A ∈ F.erase {x,c,a}, A ≠ {x,c,b} → A ∈ D)
    (free : ∀ w, ¬r x c w) (other : ∀ w, ¬r x b w) (rev : ∀ w, ¬r c x w) :
    ∃ w, r c a w := by
  have ca := (bad.triple ta).2.2
  have xa := (bad.triple ta).2.1
  have eq : ({x,c,b} : Finset α) ≠ {x,c,a} := by
    intro h
    have mem : a ∈ ({x,c,b} : Finset α) := by rw [h]; simp
    simp [xa.symm,ca.symm,ab] at mem
  obtain ⟨q,hq,added⟩ := (old.mono sub).add (mem_erase.mpr ⟨eq,tb⟩) atX free other
  have cover : ∀ A ∈ F.erase {x,c,a}, Hits q A := by
    intro A m
    by_cases h : A = {x,c,b}
    · exact ⟨x,c,b,h,(added _ _ _).mpr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)⟩
    obtain ⟨u,v,w,e,l⟩ := done A (rest A m h)
    exact ⟨u,v,w,e,(added _ _ _).mpr (.inl l)⟩
  have cx := (bad.triple ta).1.symm
  rw [insert_comm x c] at ta hq cover
  rcases bad.blocked ta atC hq cover with ⟨w,h⟩|⟨w,h⟩
  · exact False.elim (rev w (((added _ _ _).mp h).resolve_right (fun k => cx k.1)))
  exact ⟨w,((added _ _ _).mp h).resolve_right (fun k => cx k.1)⟩

theorem Bad.core_double (bad : Bad P F) (ta : {x,c,a} ∈ F) (tb : {x,c,b} ∈ F)
    (ab : a ≠ b) (all : ∀ w, Edge F x w → w = a ∨ w = b ∨ w = c)
    (xa : P x c ≠ P x a) (xb : P x c ≠ P x b) (same : P x a = P x b)
    (ca : P c x ≠ P c a) (cb : P c x ≠ P c b) : False := by
  let A : Finset α := {x,c,a}
  let B : Finset α := {x,c,b}
  let D := (F.erase A).erase B
  have subA : D ⊆ F.erase A := erase_subset _ _
  have subB : D ⊆ F.erase B := fun _ h => mem_erase.mpr
    ⟨(mem_erase.mp h).1,mem_of_mem_erase (mem_of_mem_erase h)⟩
  have df : D ⊆ F := subA.trans (erase_subset _ _)
  have ss : D ⊂ F := ⟨df,fun g => notMem_erase A F (subA (g ta))⟩
  obtain ⟨r,old,done⟩ := bad.less _ ss
  have none (w : α) : ({x,c,w} : Finset α) ∉ D := by
    intro h
    have e := (bad.edges (df h)).2
    rcases all w e.1 with h' | h' | h'
    · subst w
      exact notMem_erase A F (subA h)
    · subst w
      exact notMem_erase B F (subB h)
    exact e.2.1 h'.symm
  have free (w : α) : ¬r x c w := fun h => none w (old.good _ _ _ h).1
  have rev (w : α) : ¬r c x w := by
    intro h
    apply none w
    rw [insert_comm x c]
    exact (old.good _ _ _ h).1
  have other (y : α) (col : P x a = P x y) (w : α) : ¬r x y w := by
    intro h
    obtain ⟨m,ne⟩ := old.good _ _ _ h
    rcases all w (bad.edges (df m)).2.1 with h'|h'|h'
    · exact ne (col.symm.trans (congrArg (P x) h'.symm))
    · exact ne (col.symm.trans (same.trans (congrArg (P x) h'.symm)))
    · subst w
      exact free y ((old.pairs x).swap h)
  obtain ⟨u,hu⟩ := bad.core_demand ta tb ab ca xb old done subA
    (fun _ m ne => mem_erase.mpr ⟨ne,m⟩) free (other b same) rev
  obtain ⟨v,hv⟩ := bad.core_demand tb ta ab.symm cb xa old done subB (fun _ m ne =>
    mem_erase.mpr ⟨(mem_erase.mp m).1,mem_erase.mpr ⟨ne,mem_of_mem_erase m⟩⟩)
    free (other a rfl) rev
  have xu : x ≠ u := by rintro rfl; exact rev a ((old.pairs c).swap hu)
  have xv : x ≠ v := by rintro rfl; exact rev b ((old.pairs c).swap hv)
  have uv : u ≠ v := by
    rintro rfl
    exact ab ((old.pairs c).unique ((old.pairs c).swap hu) ((old.pairs c).swap hv))
  obtain ⟨mu,eu⟩ := old.good _ _ _ hu
  obtain ⟨mv,ev⟩ := old.good _ _ _ hv
  have cu : P c x = P c u := by
    cases t : P c x <;> cases i : P c a <;> cases j : P c u <;> simp [t,i,j] at ca eu ⊢
  have cv : P c x = P c v := by
    cases t : P c x <;> cases i : P c b <;> cases j : P c v <;> simp [t,i,j] at cb ev ⊢
  exact bad.cap c x u v (bad.edges ta).1.symm (bad.edges (df mu)).2.1
    (bad.edges (df mv)).2.1 xu xv uv cu cv

end TriangleFree.Turn
