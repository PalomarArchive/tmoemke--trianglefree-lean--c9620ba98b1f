-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCommonBase

@[expose] public section

/-! Forced turns are mutually compatible. At a touched vertex they use
the only possible pair. At any other vertex a spoke determines a unique
opposite edge bearing both colors. -/
namespace TriangleFree.Turn.Common
open Finset
variable {α : Type} [DecidableEq α] {F : Family α} {P Q : Paint α}
  {x y z a b c : α}

theorem opposed (p : Slim P F) (q : Slim Q F) (h : Touched P Q F x)
    (ey : P x y ≠ Q x y) (ez : P x z ≠ Q x z) (ne : y ≠ z) : P x y ≠ P x z := by
  obtain ⟨w,_,pw,qw⟩ := h
  have yw : y ≠ w := by rintro rfl; exact ey (pw.trans qw.symm)
  have zw : z ≠ w := by rintro rfl; exact ez (pw.trans qw.symm)
  intro eq
  cases py : P x y
  · exact q.cap _ _ _ _ ne yw zw (other ey py) (other ez (eq.symm.trans py)) qw
  · exact p.cap _ _ _ _ ne yw zw py (eq.symm.trans py) pw

theorem swap (p : Slim P F) (q : Slim Q F) (h : forced P Q F x y z) :
    forced P Q F x z y := by
  obtain ⟨t,a,b,d,r⟩ := h
  refine ⟨by rwa [pair_comm],b,a,d.symm,r.imp id ?_⟩
  rintro ⟨u,v⟩
  exact ⟨(p.sym _ _).trans u,(q.sym _ _).trans v⟩

theorem unique (p : Slim P F) (q : Slim Q F) (sz : ∀ A ∈ F, A.card = 3)
    (h : forced P Q F x a b) (k : forced P Q F x a c) : b = c := by
  obtain ⟨t,ea,eb,ab,u⟩ := h
  obtain ⟨s,_,ec,ac,v⟩ := k
  by_contra bc
  by_cases touch : Touched P Q F x
  · have ne := opposed p q touch eb ec bc
    exact ne ((show ∀ u v w : Bool, u ≠ v → u ≠ w → v = w by decide) _ _ _ ab ac)
  obtain ⟨pb,qb⟩ := u.resolve_left touch
  obtain ⟨pc,qc⟩ := v.resolve_left touch
  have xb := (distinct sz t).2.1
  have xc := (distinct sz s).2.1
  cases px : P x a
  · exact q.cap a x b c xb xc bc ((q.sym _ _).trans (other ea px)) qb qc
  · exact p.cap a x b c xb xc bc ((p.sym _ _).trans px) pb pc

theorem uses (p : Slim P F) (q : Slim Q F) (sz : ∀ A ∈ F, A.card = 3) :
    Uses P F (forced P Q F) := by
  refine ⟨fun _ => ⟨fun h => swap p q h,?_,fun h k => unique p q sz h k⟩,?_⟩
  · exact fun h => (distinct sz h.1).2.2
  · exact fun _ _ _ h => ⟨h.1,h.2.2.2.1⟩

theorem covered_opposite (p : Slim P F) (q : Slim Q F) (sz : ∀ A ∈ F, A.card = 3)
    (inc : ∀ x y, Edge F x y → P x y = true ∨ Q x y = true)
    (t : {x,y,z} ∈ F) (h : Both P Q y z) : forced P Q F x y z := by
  obtain ⟨xy,xz,_⟩ := distinct sz t
  have ey := inc x y ⟨xy,_,t,by simp,by simp⟩
  have ez := inc x z ⟨xz,_,t,by simp,by simp⟩
  have hp (a : P x y = true) (b : P x z = true) := p.safe x y z t a b h.1
  have hq (a : Q x y = true) (b : Q x z = true) := q.safe x y z t a b h.2
  refine ⟨t,?_,?_,?_,.inr h⟩
  · intro eq
    have a : P x y = true := ey.elim id fun e => eq.trans e
    exact ez.elim (hp a) (hq (eq.symm.trans a))
  · intro eq
    have a : P x z = true := ez.elim id fun e => eq.trans e
    exact ey.elim (fun e => hp e a) (fun e => hq e (eq.symm.trans a))
  · intro eq
    rcases ey with a | a
    · exact hp a (eq.symm.trans a)
    rcases ez with b | b
    · exact hp (eq.trans b) b
    · exact hq a b

end TriangleFree.Turn.Common
