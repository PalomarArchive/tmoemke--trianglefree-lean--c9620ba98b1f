-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainBase

@[expose] public section

namespace TriangleFree.Graph.TurnRule
open Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {T : Finset G.Page}
    {P Q : G.Page} {K : TurnKey n m} {i j : Fin m} {v : Fin n} {R : G.TurnRule M}

structure Selection (P : G.Page) (M : Word m) (K : TurnKey n m) where
  blue : Fin m
  red : Fin m
  site : Fin n
  left : blue ∈ P.val
  right : red ∈ P.val
  b0 : M blue = false
  b1 : reported K.2 blue = true
  r1 : M red = true
  r0 : reported K.2 red = false
  meetB : (G.edge blue).1 = site ∨ (G.edge blue).2 = site
  meetR : (G.edge red).1 = site ∨ (G.edge red).2 = site

theorem choose_selection (hm : G.Feasible M) (ok : G.Feasible (reported K.2))
    (vis : ∀ i ∈ P.val, M i = true ∨ reported K.2 i = true) : Nonempty (Selection P M K) := by
  obtain ⟨i,hi,off⟩ := not_forall.mp (((G.feasible_iff_avoids _).mp hm).2 P (mem_univ _))
    |>.imp fun i h => not_imp.mp h
  obtain ⟨j,hj,out⟩ := not_forall.mp (((G.feasible_iff_avoids _).mp ok).2 P (mem_univ _))
    |>.imp fun j h => not_imp.mp h
  obtain ⟨v,a,b⟩ := page_meet hi hj
  exact ⟨⟨i,j,v,hi,hj,Bool.eq_false_iff.mpr off,(vis i hi).resolve_left off,
    (vis j hj).resolve_right out,Bool.eq_false_iff.mpr out,a,b⟩⟩

namespace Selection
variable (c : Selection P M K)

def turn (v : Fin n) (i j : Fin m) :=
  v = c.site ∧ ((i = c.blue ∧ j = c.red) ∨ (i = c.red ∧ j = c.blue))

theorem ne : c.blue ≠ c.red := by
  intro eq
  have wrong := c.b0
  rw [eq,c.r1] at wrong
  contradiction

theorem disjoint (v : Fin n) : Prescription (c.turn v) := by
  constructor
  · rintro i j ⟨h,⟨p,q⟩|⟨p,q⟩⟩
    · exact ⟨h,.inr ⟨q,p⟩⟩
    · exact ⟨h,.inl ⟨q,p⟩⟩
  · rintro i j ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact c.ne
    · exact c.ne.symm
  rintro i j k ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨_,⟨h,rfl⟩|⟨h,rfl⟩⟩
  · rfl
  · exact (c.ne h).elim
  · exact (c.ne.symm h).elim
  · rfl

theorem valid (h : c.turn v i j) :
    i ∈ P.val ∧ ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧
    M i ≠ reported K.2 i ∧ M j = reported K.2 i := by
  rcases h with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨c.left,c.meetB,by rw [c.b0,c.b1]; decide,c.r1.trans c.b1.symm⟩
  exact ⟨c.right,c.meetR,by rw [c.r1,c.r0]; decide,c.b0.trans c.r0.symm⟩

end Selection

end TriangleFree.Graph.TurnRule
