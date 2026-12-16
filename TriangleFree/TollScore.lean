-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TollBase

@[expose] public section

/-! A split preserving every common triangle exclusion cannot increase
the number of copies of any full triangle. The vertex charge decreases
under interval-preserving redistribution of the degrees. -/
namespace TriangleFree.Graph
open Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

private theorem toll_vertex {a b x y : ℚ} (ha : a ≤ max x y) (hb : b ≤ max x y)
    (tot : a + b = x + y) :
    max 0 (a-1) + max 0 (b-1) ≤ max 0 (x-1) + max 0 (y-1) := by
  have x0 := le_max_left (0:ℚ) (x-1)
  have x1 := le_max_right (0:ℚ) (x-1)
  have y0 := le_max_left (0:ℚ) (y-1)
  have y1 := le_max_right (0:ℚ) (y-1)
  have cap : max x y ≤ max 0 (x-1) + max 0 (y-1) + 1 := max_le (by linarith) (by linarith)
  rcases max_choice (0:ℚ) (a-1) with u|u <;>
    rcases max_choice (0:ℚ) (b-1) with v|v <;> rw [u,v] <;> linarith

private theorem toll_page {X Y A B : Word m} (K : G.Page) {c : ℚ} (pos : 0 ≤ c)
    (ha : G.Avoids (univ.filter fun K => ¬G.Filled K X ∧ ¬G.Filled K Y) A)
    (hb : G.Avoids (univ.filter fun K => ¬G.Filled K X ∧ ¬G.Filled K Y) B)
    (sp : Split X Y A B) :
    (if G.Filled K A then c else 0) + (if G.Filled K B then c else 0) ≤
      (if G.Filled K X then c else 0) + (if G.Filled K Y then c else 0) := by
  have both (a : G.Filled K A) (b : G.Filled K B) : G.Filled K X ∧ G.Filled K Y := by
    have forced (t : Fin m) (ht : t ∈ K.val) : X t = true ∧ Y t = true := by
      have count := sp t
      rw [a t ht,b t ht] at count
      cases hx : X t <;> cases hy : Y t <;> norm_num [bit,hx,hy] at count
      exact ⟨rfl,rfl⟩
    exact ⟨fun t ht => (forced t ht).1,fun t ht => (forced t ht).2⟩
  by_cases none : ¬G.Filled K X ∧ ¬G.Filled K Y
  · have mem : K ∈ univ.filter (fun K => ¬G.Filled K X ∧ ¬G.Filled K Y) :=
      mem_filter.mpr ⟨mem_univ K,none⟩
    rw [ite_eq_right (show ¬ G.Filled K A from ha K mem),
      ite_eq_right (show ¬ G.Filled K B from hb K mem),ite_eq_right none.1,ite_eq_right none.2]
  have first : c ≤ (if G.Filled K X then c else 0) + (if G.Filled K Y then c else 0) := by
    by_cases hx : G.Filled K X
    · rw [ite_eq_left hx]
      exact le_add_of_nonneg_right (by split <;> simp [pos])
    · rw [ite_eq_right hx, ite_eq_left (Classical.byContradiction fun hy => none ⟨hx,hy⟩),zero_add]
  by_cases a : G.Filled K A
  · by_cases b : G.Filled K B
    · obtain ⟨hx,hy⟩ := both a b
      rw [ite_eq_left a,ite_eq_left b,ite_eq_left hx,ite_eq_left hy]
    · simpa only [ite_eq_left a,ite_eq_right b,add_zero] using first
  · rw [ite_eq_right a,zero_add]
    split
    · exact first
    · exact pos.trans first

theorem toll_le (w : Vec m) (D : G.Page → ℚ) (η : Vec n) {X Y A B : Word m}
    (pos : ∀ K, 0 ≤ D K) (nn : ∀ v, 0 ≤ η v)
    (ha : G.Avoids (univ.filter fun K => ¬G.Filled K X ∧ ¬G.Filled K Y) A)
    (hb : G.Avoids (univ.filter fun K => ¬G.Filled K X ∧ ¬G.Filled K Y) B)
    (sp : Split X Y A B)
    (bounds : ∀ v, min (G.degree X v) (G.degree Y v) ≤ G.degree A v ∧
      G.degree A v ≤ max (G.degree X v) (G.degree Y v) ∧
      min (G.degree X v) (G.degree Y v) ≤ G.degree B v ∧
      G.degree B v ≤ max (G.degree X v) (G.degree Y v))
    (total : ∀ w, value w A + value w B = value w X + value w Y) :
    G.toll w D η X + G.toll w D η Y ≤ G.toll w D η A + G.toll w D η B := by
  have pages := sum_le_sum (s := univ) (fun K _ => G.toll_page K (pos K) ha hb sp)
  rw [sum_add_distrib,sum_add_distrib] at pages
  have verts := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left
    (toll_vertex (bounds v).2.1 (bounds v).2.2.2 (total (G.incidence v))) (nn v))
  simp only [mul_add,sum_add_distrib] at verts
  unfold toll
  linarith only [pages,verts,total w]

end TriangleFree.Graph
