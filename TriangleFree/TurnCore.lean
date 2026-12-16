-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCoreDouble
public import TriangleFree.TurnCoreRim

@[expose] public section

/-!
A family with no tip and no covering by turns. At degree three the two
triangles containing the unique minority incidence are both required.
The two potential turn corners opposite the degree-three site force a
dense link unless those triangles can be removed together.
-/
namespace TriangleFree.Turn
open Finset Graph.Visible
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}
    {x a b c : α}

theorem Bad.core_next (bad : Bad P F) (ta : {x,c,a} ∈ F)
    (all : ∀ w, Edge F x w → w = a ∨ w = b ∨ w = c)
    (same : P x a = P x b) (op : P x a ≠ P x c) : {x,c,b} ∈ F := by
  rcases bad.conflict ta op.symm with ⟨w,wa,t,_⟩ | ⟨w,wc,t,ne⟩
  · obtain ⟨_,xw,cw⟩ := bad.edges t
    rcases all w xw with e|e|e
    · exact (wa e).elim
    · exact e ▸ t
    · exact (cw.1 e.symm).elim
  obtain ⟨_,xw,aw⟩ := bad.edges t
  rcases all w xw with e|e|e
  · exact (aw.1 e.symm).elim
  · exact (ne (same.trans (congrArg (P x) e.symm))).elim
  · exact (wc e).elim

theorem Bad.core_pair (bad : Bad P F) (xc : Edge F x c)
    (all : ∀ w, Edge F x w → w = a ∨ w = b ∨ w = c)
    (same : P x a = P x b) (op : P x a ≠ P x c) :
    {x,c,a} ∈ F ∧ {x,c,b} ∈ F := by
  obtain ⟨w,t⟩ := bad.core_triangle xc
  obtain ⟨_,xw,cw⟩ := bad.edges t
  rcases all w xw with e|e|e
  · subst w
    exact ⟨t,bad.core_next t all same op⟩
  · subst w
    have swap : ∀ z, Edge F x z → z = b ∨ z = a ∨ z = c := by
      intro z h
      rw [or_left_comm]
      exact all z h
    exact ⟨bad.core_next t swap same.symm (same ▸ op),t⟩
  · exact (cw.1 e.symm).elim

theorem Bad.core_other (bad : Bad P F) (ta : {x,c,a} ∈ F) (tb : {x,c,b} ∈ F)
    (ab : a ≠ b) (no : ¬Edge F a b)
    (all : ∀ w, Edge F x w → w = a ∨ w = b ∨ w = c)
    (op : P x a ≠ P x c) (col : P c x = P c a) : CoreRim F := by
  have ac : P a x ≠ P a c := by
    rw [bad.sym a x,bad.sym a c,← col,bad.sym c x]
    exact op
  have cb := bad.cap c x a b (bad.edges ta).1.symm (bad.edges ta).2.2 (bad.edges tb).2.2
    (bad.triple ta).2.1 (bad.triple tb).2.1 ab col
  refine bad.core_fourth ta tb ab no ?_ ?_
  · have t : {a,x,c} ∈ F := by rw [insert_comm a x,pair_comm a c]; exact ta
    rcases bad.conflict t ac with ⟨w,wc,s,_⟩|⟨w,wx,s,_⟩
    · obtain ⟨_,aw,xw⟩ := bad.edges s
      rcases all w xw with e|e|e
      · exact (aw.1 e.symm).elim
      · exact (no (e ▸ aw)).elim
      · exact (wc e).elim
    · exact ⟨w,wx,(bad.edges s).2.2,(bad.edges s).2.1⟩
  · have t : {c,x,b} ∈ F := by rw [insert_comm c x]; exact tb
    rcases bad.conflict t cb with ⟨w,wb,s,ne⟩|⟨w,wx,s,_⟩
    · obtain ⟨_,cw,xw⟩ := bad.edges s
      rcases all w xw with e|e|e
      · exact (ne (col.trans (congrArg (P c) e.symm))).elim
      · exact (wb e).elim
      · exact (cw.1 e.symm).elim
    · exact ⟨w,wx,(bad.edges s).2.1,(bad.edges s).2.2⟩

theorem Bad.core [Fintype α] (bad : Bad P F)
    (no_tip : ∀ ⦃x a b⦄, {x,a,b} ∈ F → (∀ y, Edge F x y → y=a ∨ y=b) → False) :
    (∀ x y, Edge F x y → (univ.filter (Edge F x)).card = 4) ∨
    ∃ (x : α) (N : Finset α), (∀ y ∈ N, Edge F x y) ∧ 3 ≤ N.card ∧
      2 * N.card ≤ mass (Edge F) N N ∧ ∃ a ∈ N, ∃ b ∈ N, {x,a,b} ∈ F := by
  by_cases full : ∀ x y, Edge F x y → (univ.filter (Edge F x)).card = 4
  · exact .inl full
  right
  push Not at full
  obtain ⟨x,y,h,small⟩ := full
  obtain ⟨a,b,c,ab,_,_,_,_,xc,all,same,op⟩ := bad.core_three no_tip h small
  obtain ⟨ta,tb⟩ := bad.core_pair xc all same op
  by_cases link : Edge F a b
  · exact bad.core_K4 ta tb link
  have op' : P x b ≠ P x c := same ▸ op
  by_cases ca : P c x = P c a
  · exact bad.core_other ta tb ab link all op ca
  by_cases cb : P c x = P c b
  · exact bad.core_other tb ta ab.symm (fun e => link e.symm)
      (fun w e => by rw [or_left_comm]; exact all w e) op' cb
  exact False.elim (bad.core_double ta tb ab all op.symm op'.symm same ca cb)

end TriangleFree.Turn
