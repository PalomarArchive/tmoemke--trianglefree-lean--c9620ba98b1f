-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarAction
public import TriangleFree.EarCount
public import TriangleFree.EarDouble
public import TriangleFree.VisibleEarWheel

@[expose] public section

/-! A component with four units of simple deficit and minimum degree
three has a universal vertex whose neighbors induce a 2-regular graph. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}

theorem component_center (a : G.Feasible M) (b : G.Feasible N) (r : G.Rigid M N)
    (t : Tri (G.unionAdj M N) A)
    (dense : let S := component (G.unionAdj M N) A
             mass (Link (G.unionAdj M N) A) S S + 4 = 4*S.card)
    (high : let S := component (G.unionAdj M N) A
            ∀ x ∈ S, 3 ≤ (S.filter (Link (G.unionAdj M N) A x)).card) :
    let S := component (G.unionAdj M N) A
    let E := Link (G.unionAdj M N) A
    ∃ x ∈ S, let D := S.filter (E x)
      S = insert x D ∧ 3 ≤ D.card ∧ D.card ≤ 4 ∧ 2 * D.card ≤ mass E D D ∧
        ∀ y ∈ D, (D.filter (E y)).card ≤ 2 := by
  let R := G.unionAdj M N
  let E := Link R A
  let S := component R A
  obtain ⟨x,hx,rich⟩ := ear_double_mass (R := R) (A := A) (T := triangles R A)
    (fun _ h => mem_triangles.mp h) (ear_equal t dense) dense
  let D := S.filter (E x)
  have size := link_small (G.small_union a b) A x D (fun _ h => (mem_filter.mp h).2)
  refine ⟨x,hx,wheel_closed dense high hx rich,high x hx,size,rich,fun y hy => ?_⟩
  have adj : G.unionAdj M N x y := link_sub (mem_filter.mp hy).2
  apply le_trans _ (G.at_most_two a b r adj)
  refine card_le_card fun z hz => ?_
  obtain ⟨hd,e⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_univ _,link_sub (mem_filter.mp hd).2,link_sub e⟩

theorem component_exclusive
    (zero : edges (common (G.paint M) (G.paint N) (Link (G.unionAdj M N) A))
      (component (G.unionAdj M N) A) = 0)
    (x y : Fin n) (e : Link (G.unionAdj M N) A x y) :
    G.paint N x y = !(G.paint M x y) := by
  let S := component (G.unionAdj M N) A
  let E := Link (G.unionAdj M N) A
  let C := common (G.paint M) (G.paint N) E
  have sym (i j) : C i j → C j i := fun h =>
    ⟨link_sym _ _ _ _ h.1,(G.paint_symm M _ _).trans h.2.1,(G.paint_symm N _ _).trans h.2.2⟩
  have z : mass C S S = 0 :=
    (handshake sym (fun _ h => h.1.1 rfl) S).trans (by rw [show edges C S = 0 from zero,mul_zero])
  have no : ¬ C x y := by
    intro both
    obtain ⟨_,B,h,u,v⟩ := e
    have pos : 0 < (S.filter (C x)).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨h.sub v,both⟩⟩
    exact pos.not_ge ((single_le_sum (f := fun i => (S.filter (C i)).card)
      (fun _ _ => Nat.zero_le _) (h.sub u)).trans z.le)
  have present : G.unionAdj M N x y := link_sub e
  unfold unionAdj at present
  cases pm : G.paint M x y
  · exact present.resolve_left (by simp [pm])
  · exact Bool.eq_false_iff.mpr (fun pn => no ⟨e,pm,pn⟩)

end TriangleFree.Graph
