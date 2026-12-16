-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleBase

@[expose] public section

/-! Symmetric adjacency functions for the two colors of the union. -/
namespace TriangleFree.Graph
variable {n m : ℕ} (G : Graph n m)

def paint (M : Word m) (x y : Fin n) : Bool :=
  decide (∃ i, M i = true ∧ (G.edge i = (x,y) ∨ G.edge i = (y,x)))

theorem paint_symm (M : Word m) (x y : Fin n) :
    G.paint M x y = G.paint M y x := by simp [paint, or_comm]

theorem paint_iff (M : Word m) {x y : Fin n} (lt : x < y) :
    G.paint M x y = true ↔ ∃ i, M i = true ∧ G.edge i = (x,y) := by
  simp only [paint, decide_eq_true_eq]
  refine ⟨?_, fun ⟨i,h,e⟩ => ⟨i,h,.inl e⟩⟩
  rintro ⟨i,h,e|e⟩
  · exact ⟨i,h,e⟩
  · have l := G.ordered i
    rw [e] at l
    exact (lt.asymm l).elim

theorem paint_edge (M : Word m) (i : Fin m) :
    G.paint M (G.edge i).1 (G.edge i).2 = M i := by
  apply Bool.eq_iff_iff.mpr
  rw [G.paint_iff M (G.ordered i)]
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,h,e⟩
  exact G.simple (show G.edge j = G.edge i from e) ▸ h

theorem paint_irrefl (M : Word m) (x : Fin n) : G.paint M x x = false := by
  simp only [paint, or_self, decide_eq_false_iff_not, not_exists, not_and]
  intro i _ e
  have l := G.ordered i
  rw [e] at l
  exact lt_irrefl x l

theorem degree_paint (M : Word m) (x : Fin n) :
    G.degree M x = ∑ y, bit (G.paint M x y) := by
  let f (i : Fin m) := if (G.edge i).1 = x then (G.edge i).2 else (G.edge i).1
  let S := Finset.univ.filter (fun i => (G.edge i).1 = x ∨ (G.edge i).2 = x)
  have orient (i) (hi : i ∈ S) : G.edge i = (x, f i) ∨ G.edge i = (f i, x) := by
    have d := (Finset.mem_filter.mp hi).2
    unfold f
    split
    · left; exact Prod.ext (by assumption) rfl
    · right; exact Prod.ext rfl (d.resolve_left (by assumption))
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    have a := G.ordered i
    have b := G.ordered j
    apply G.simple
    rcases orient i hi with h|h <;> rcases orient j hj with g|g <;>
      rw [h] at a ⊢ <;> rw [g] at b ⊢ <;> rw [e] at a ⊢
    · exact (a.asymm b).elim
    · exact (a.asymm b).elim
  have d : G.degree M x = ∑ i ∈ S, bit (M i) := by
    simp [degree, value, incidence, S, Finset.sum_filter, ite_mul]
  rw [d]
  have sub : ∑ y, bit (G.paint M x y) = ∑ y ∈ S.image f, bit (G.paint M x y) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ h
    cases t : G.paint M x y
    · rfl
    simp only [paint, decide_eq_true_eq] at t
    obtain ⟨i,_,e|e⟩ := t <;> exfalso <;> apply h <;> apply Finset.mem_image.mpr
    · exact ⟨i,by simp [S,e], by simp [f,e]⟩
    · have l := G.ordered i
      rw [e] at l
      exact ⟨i,by simp [S,e], by simp [f,e,show y ≠ x from l.ne]⟩
  rw [sub, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := G.paint_edge M i
  rcases orient i hi with e|e <;> rw [e] at h
  · exact congrArg bit h.symm
  · rw [G.paint_symm]; exact congrArg bit h.symm

def Safe {α : Type*} (P : α → α → Bool) : Prop :=
  ∀ x y z, P x y = true → P x z = true → P y z = true → False

theorem paint_safe (M : Word m) (h : G.Feasible M) : Safe (G.paint M) := by
  have sorted (x y z : Fin n) (xy : x ≤ y) (yz : y ≤ z)
      (a : G.paint M x y = true) (b : G.paint M x z = true)
      (c : G.paint M y z = true) : False := by
    have i : x < y := xy.lt_of_ne (by rintro rfl; simp [paint_irrefl] at a)
    have j : y < z := yz.lt_of_ne (by rintro rfl; simp [paint_irrefl] at c)
    obtain ⟨u,hu,eu⟩ := (G.paint_iff M i).mp a
    obtain ⟨v,hv,ev⟩ := (G.paint_iff M (i.trans j)).mp b
    obtain ⟨w,hw,ew⟩ := (G.paint_iff M j).mp c
    have := h.2 u v w (by simp [Triangle,eu,ev,ew]) hu hv
    simp [hw] at this
  intro x y z a b c
  have a' : G.paint M y x = true := (G.paint_symm M _ _).trans a
  have b' : G.paint M z x = true := (G.paint_symm M _ _).trans b
  have c' : G.paint M z y = true := (G.paint_symm M _ _).trans c
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · exact sorted x y z xy yz a b c
    rcases le_total x z with xz|zx
    · exact sorted x z y xz zy b a c'
    · exact sorted z x y zx xy b' c' a
  · rcases le_total x z with xz|zx
    · exact sorted y x z yx xz a' c b
    rcases le_total y z with yz|zy
    · exact sorted y z x yz zx c a' b'
    · exact sorted z y x zy yx c' b' a'

theorem feasible_of_safe (M : Word m) (h : ∀ x, G.degree M x ≤ 2)
    (s : Safe (G.paint M)) : G.Feasible M := by
  refine ⟨h,fun i j k t a b => ?_⟩
  cases c : M k
  · rfl
  exfalso
  apply s (G.edge i).1 (G.edge i).2 (G.edge j).2
  · rwa [G.paint_edge]
  · rwa [t.1,G.paint_edge]
  · rwa [t.2.1,t.2.2,G.paint_edge]

end TriangleFree.Graph
