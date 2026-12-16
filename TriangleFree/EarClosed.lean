-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleLayer
public import TriangleFree.InnerRigid

@[expose] public section

/-! Inspecting the vertices of a complete reported component determines its
true link relation. A first missing triangle would share an edge with a
known triangle, so every edge of the missing triangle has a known end. -/
namespace TriangleFree.Graph
open Finset Visible DoubleWord
open scoped Classical

namespace Visible
variable {α : Type*} [DecidableEq α] [Fintype α] {R U : α → α → Prop} {A : Finset α}

theorem closed_reach (t : Tri R A) (agree : ∀ x ∈ component R A, ∀ y, R x y ↔ U x y)
    (rs : ∀ x y, R x y → R y x) (us : ∀ x y, U x y → U y x) :
    Reach U A = Reach R A := by
  have inside {B : Finset α} (h : Reach R A B) (x : α) (hx : x ∈ B) :
      x ∈ component R A := mem_filter.mpr ⟨mem_univ _,B,h,hx⟩
  funext B
  apply propext
  constructor
  · rintro ⟨k,T,r⟩
    have along (i : ℕ) (hi : i ≤ k) : Reach R A (T i) := by
      induction i with
      | zero => rw [r.src]; exact t.refl
      | succ i ih =>
        have prev := ih (by omega)
        have next := r.next i hi
        have tri := r.all (i+1) hi
        have size : (T (i+1) \ T i).card ≤ 1 := by
          have eq := card_sdiff_add_card_inter (T (i+1)) (T i)
          rw [inter_comm,tri.1] at eq
          omega
        refine prev.step ⟨tri.1,?_⟩ next
        intro x hx y hy diff
        have e := tri.sub hx hy diff
        by_cases xx : x ∈ T i
        · exact (agree x (inside prev x xx) y).mpr e
        by_cases yy : y ∈ T i
        · exact rs y x ((agree y (inside prev y yy) x).mpr (us x y e))
        exact (diff (card_le_one_iff.mp size (mem_sdiff.mpr ⟨hx,xx⟩)
          (mem_sdiff.mpr ⟨hy,yy⟩))).elim
    rw [← r.dst]
    exact along k le_rfl
  · rintro ⟨k,T,r⟩
    refine ⟨k,T,r.src,r.dst,?_,r.next⟩
    intro i hi
    have old : Reach R A (T i) := ⟨i,T,r.truncate i hi⟩
    exact ⟨(r.all i hi).1,fun x hx y hy ne =>
      (agree x (inside old x hx) y).mp ((r.all i hi).sub hx hy ne)⟩

end Visible

variable {n m : ℕ} (G : Graph n m) {M : Word m} {A : Finset (Fin n)}
    {s : Finset (Fin n × Star m)}

theorem inner_paint (N : Word m) (x : Fin n) (hx : innerQuery s x) (y : Fin n) :
    G.paint (G.innerView s N) x y = G.paint N x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [paint,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h,e⟩
    refine ⟨i,?_,e⟩
    unfold innerView at h
    split at h
    · exact h
    · contradiction
  · rintro ⟨i,h,e⟩
    have touch : G.innerTouch s i := by
      unfold innerTouch
      rcases e with e|e
      · rw [e]; exact Or.inl hx
      · rw [e]; exact Or.inr hx
    exact ⟨i,by rw [innerView,ite_eq_left touch,h],e⟩

theorem closed_agree {B : DoubleWord n m} (hB : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3) (r : Query.Reports (G.encodeStar hB tags) s)
    (t : Tri (G.unionAdj M (reported s)) A)
    (closed : ∀ v ∈ component (G.unionAdj M (reported s)) A, innerQuery s v) :
    Tri (G.unionAdj M (first B)) A ∧
    component (G.unionAdj M (first B)) A = component (G.unionAdj M (reported s)) A ∧
    Link (G.unionAdj M (first B)) A = Link (G.unionAdj M (reported s)) A ∧
    ∀ x ∈ component (G.unionAdj M (reported s)) A, ∀ y,
      G.paint (reported s) x y = G.paint (first B) x y := by
  have eq (x) (hx : x ∈ component (G.unionAdj M (reported s)) A) (y) :
      G.paint (reported s) x y = G.paint (first B) x y := by
    rw [G.innerView_reported hB tags r,G.inner_paint _ x (closed x hx)]
  have sym (N : Word m) (x y) : G.unionAdj M N x y → G.unionAdj M N y x := by
    intro h
    rw [unionAdj,G.paint_symm M,G.paint_symm N]
    exact h
  have same := closed_reach (U := G.unionAdj M (first B)) t
    (fun x hx y => by rw [unionAdj,unionAdj,eq x hx y]) (sym _) (sym _)
  have seed : Reach (G.unionAdj M (first B)) A A := by rw [same]; exact t.refl
  refine ⟨seed.end_tri,?_,?_,eq⟩
  · simp only [component,same]
  · funext x y
    simp only [Link,same]

end TriangleFree.Graph
