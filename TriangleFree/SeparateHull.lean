-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SeparateDirection
public import TriangleFree.Graph
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! Exterior points of a binary polytope admit short integral cuts.
This includes the empty polytope and every lower-dimensional face. -/
namespace TriangleFree.Strong
open Finset

variable {m : ℕ}

def incidence (M : Word m) : Fin m → ℤ := fun i => if M i then 1 else 0

def vertex (M : Word m) : Fin m → ℝ := castRow (incidence M)

def hull (F : Word m → Prop) : Set (Fin m → ℝ) :=
  convexHull ℝ (Set.range (fun i : Subtype F => vertex i.val))

theorem mem_hull {F : Word m → Prop} {M : Word m} (h : F M) : vertex M ∈ hull F :=
  subset_convexHull ℝ _ ⟨⟨M,h⟩,rfl⟩

theorem valid (F : Word m → Prop) (w : Fin m → ℝ) (r : ℝ) :
    (∀ y ∈ hull F, y ⬝ᵥ w ≤ r) ↔ ∀ M, F M → vertex M ⬝ᵥ w ≤ r := by
  refine ⟨fun h _ hM => h _ (mem_hull hM),fun h => ?_⟩
  have lin : IsLinearMap ℝ (fun y => y ⬝ᵥ w) :=
    ⟨fun _ _ => add_dotProduct _ _ _,fun _ _ => smul_dotProduct _ _ _⟩
  apply convexHull_min _ (convex_halfSpace_le lin r)
  rintro _ ⟨M,rfl⟩
  exact h M.val M.property

theorem vertex_separator (F : Word m → Prop) (x : Fin m → ℝ) (out : x ∉ hull F) :
    ∃ w : Fin m → ℝ, ∀ M, F M → vertex M ⬝ᵥ w < x ⬝ᵥ w := by
  let V := fun i : Subtype F => vertex i.val
  obtain ⟨f,r,hx,hs⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range V).isClosed_convexHull ℝ) out
  let e (i j : Fin m) : ℝ := if i = j then 1 else 0
  let w (i : Fin m) := f (e i)
  have eq (z : Fin m → ℝ) : z ⬝ᵥ w = f z := by
    have expand : ∑ i, z i • e i = z := by ext j; simp [e]
    have he := congrArg f expand
    rw [map_sum] at he
    simpa only [dotProduct,w,map_smul,smul_eq_mul] using he
  refine ⟨-w, fun M hM => ?_⟩
  rw [dotProduct_neg,dotProduct_neg,eq,eq,neg_lt_neg_iff]
  exact hx.trans (hs _ (mem_hull hM))

/-- Keep a maximum vertex fixed and replace the strict objective by an
integral one. The rows of the normal cone are differences of two words. -/
theorem short_separator (F : Word m → Prop) (x : Fin m → ℝ) (out : x ∉ hull F) :
    ∃ p : Fin m → ℤ, (∀ j, |p j| ≤ (m.factorial : ℤ)) ∧
      ∀ M, F M → vertex M ⬝ᵥ castRow p < x ⬝ᵥ castRow p := by
  classical
  by_cases ne : ∃ M, F M
  case neg =>
    exact ⟨0,fun j => by simp, fun M hM => (ne ⟨M,hM⟩).elim⟩
  obtain ⟨w,hw⟩ := vertex_separator F x out
  obtain ⟨N,hN⟩ := ne
  obtain ⟨a,_,hbest⟩ := (univ : Finset (Subtype F)).exists_max_image
    (fun i => vertex i.val ⬝ᵥ w) ⟨⟨N,hN⟩,mem_univ _⟩
  let A (i : Subtype F) := incidence i.val - incidence a.val
  have ha (i : Subtype F) (j : Fin m) : |A i j| ≤ 1 := by
    cases e : i.val j <;> cases f : a.val j <;> simp [A,incidence,e,f]
  have eval (i : Subtype F) (z : Fin m → ℝ) :
      castRow (A i) ⬝ᵥ z = vertex i.val ⬝ᵥ z - vertex a.val ⬝ᵥ z := by
    have eq : castRow (A i) = vertex i.val - vertex a.val := by
      ext j
      simp [A,castRow,vertex]
    rw [eq,sub_dotProduct]
  have ok (i) : castRow (A i) ⬝ᵥ w ≤ 0 := by
    rw [eval,sub_nonpos]
    exact hbest i (mem_univ _)
  have pos : 0 < (x - vertex a.val) ⬝ᵥ w := by
    rw [sub_dotProduct,sub_pos]
    exact hw _ a.property
  obtain ⟨p,hp,hmax,hpos⟩ := shortDirection A ha _ w ok pos
  rw [sub_dotProduct,sub_pos] at hpos
  refine ⟨p,hp,fun M hM => lt_of_le_of_lt ?_ hpos⟩
  have he := hmax ⟨M,hM⟩
  rw [eval,sub_nonpos] at he
  exact he

def price (p : Fin m → ℤ) (M : Word m) : ℤ := incidence M ⬝ᵥ p

theorem price_real (p : Fin m → ℤ) (M : Word m) :
    (price p M : ℝ) = vertex M ⬝ᵥ castRow p := by
  simp [price,vertex,castRow,dotProduct]

theorem price_bound {p : Fin m → ℤ} (hp : ∀ j, |p j| ≤ (m.factorial : ℤ)) (M : Word m) :
    |price p M| ≤ ((m * m.factorial : ℕ) : ℤ) := by
  unfold price dotProduct
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin m, (m.factorial : ℤ) := by
      refine sum_le_sum (fun j _ => ?_)
      cases h : M j <;> simp [incidence,h,hp j]
    _ = _ := by simp

/-- A cut is returned as an integral normal and right-hand side.
The zero normal with right-hand side -1 certifies an empty family. -/
theorem exterior_iff (F : Word m → Prop) (x : Fin m → ℝ) :
    x ∉ hull F ↔ ∃ (p : Fin m → ℤ) (b : ℤ),
      (∀ j, |p j| ≤ (m.factorial : ℤ)) ∧ |b| ≤ ((m * m.factorial : ℕ) : ℤ) + 1 ∧
      (∀ y ∈ hull F, y ⬝ᵥ castRow p ≤ b) ∧ (b : ℝ) < x ⬝ᵥ castRow p := by
  classical
  refine ⟨fun out => ?_,fun ⟨_,_,_,_,h,s⟩ hx => s.not_ge (h _ hx)⟩
  obtain ⟨p,hp,hw⟩ := short_separator F x out
  by_cases ne : ∃ M, F M
  · obtain ⟨M,hM⟩ := ne
    obtain ⟨a,_,best⟩ := (univ : Finset (Subtype F)).exists_max_image
      (fun i => vertex i.val ⬝ᵥ castRow p) ⟨⟨M,hM⟩,mem_univ _⟩
    refine ⟨p,price p a.val,hp,(price_bound hp a.val).trans (by omega),?_⟩
    rw [price_real,valid]
    exact ⟨fun N hN => best ⟨N,hN⟩ (mem_univ _),hw _ a.property⟩
  · refine ⟨0,-1,fun j => by simp,by simp; positivity,?_,?_⟩
    · rw [valid]
      exact fun M hM => (ne ⟨M,hM⟩).elim
    · simp [castRow,dotProduct]

end TriangleFree.Strong
