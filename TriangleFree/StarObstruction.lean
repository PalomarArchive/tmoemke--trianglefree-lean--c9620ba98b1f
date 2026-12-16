-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarCritical

@[expose] public section

/-! A failure of exactness is equivalent to one positive normalized
comparison with a nonempty indispensable family. This also accounts for
the elementary inequalities that were added outside the lift. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m} {w : Vec m}

theorem rows_sparse (hk : 1 < k) {a : Vec m} (row : G.rows M a) : G.Sparse k a := by
  rcases row with ⟨i,_,rfl⟩|⟨v,_,rfl⟩
  · refine ⟨{(G.edge i).1},by simpa using hk,fun j hj => ?_⟩
    by_cases h : j = i
    · simp [h]
    · simp [lower,h] at hj
  · refine ⟨{v},by simpa using hk,fun i hi => ?_⟩
    simp [incidence] at hi
    simpa using (or_iff_not_imp_left.mpr hi)

theorem law_mem (hm : G.Feasible M) (hk : 1 < k) (P : Law (Fin n) (Star m) k)
    (sound : Sound (G.starSpec (G.Screen M)) P) :
    G.cone M (G.system k M) (gain (G.starSpec (G.Screen M)) M P.mass) := by
  let D := G.starSpec (G.Screen M)
  let y := gain D M P.mass
  have hn : ∀ a, G.rows M a → dot a y ≤ 0 := by
    intro a row
    have le := (G.rows_valid ((G.local_cone M).zero) a row).2.1
    have best : Best G.family a M :=
      ⟨(G.mem_family _).mpr hm,fun X hx => sub_nonpos.mp (by rw [← dot_diff]; exact le _ hx)⟩
    exact G.sparse_law sound best (G.rows_sparse hk row)
  refine ⟨⟨fun i hi => ?_,fun v hv => hn _ (.inr ⟨v,hv,rfl⟩)⟩,?_⟩
  · have h := hn _ (.inl ⟨i,hi,rfl⟩)
    rw [dot_lower] at h
    exact neg_nonpos.mp h
  · apply (projects_iff D M k (by omega) y).mpr
    exact ⟨P.mass,⟨P.nonneg,fun s hs pos =>
      ⟨P.coherent_positive hs pos,sound s hs pos⟩,P.step⟩,rfl⟩

def Violation (k : ℕ) (M : Word m) : Prop :=
  ∃ (w : Vec m) (P : Law (Fin n) (Star m) k), G.Critical k M w ∧
    Sound (G.starSpec (G.Screen M)) P ∧
    0 < dot w (gain (G.starSpec (G.Screen M)) M P.mass)

theorem exact_iff_no_violation (hm : G.Feasible M) (hk : 3 ≤ k) :
    Exact G.family M (G.cone M (G.system k M)) ↔ ¬G.Violation k M := by
  constructor
  · rintro exactness ⟨w,P,h,sound,pos⟩
    obtain ⟨μ,nn,eq⟩ := (exactness _).mp (G.law_mem hm (by omega : 1 < k) P sound)
    rw [eq,dot_mix] at pos
    apply pos.not_ge
    refine sum_nonpos fun X hx => mul_nonpos_of_nonneg_of_nonpos (nn X hx) ?_
    rw [dot_diff]
    exact sub_nonpos.mpr (h.best.2 X hx)
  · intro no
    apply exact_at ((G.mem_family M).mpr hm)
    exact G.critical_bound hm hk (fun w h P p => le_of_not_gt fun pos =>
      no ⟨w,P,h,p,pos⟩)

theorem Critical.unrestricted_gap {G : Graph n m} (h : G.Critical k M w) :
    ∃ X, (∀ v, G.degree X v ≤ 2) ∧ value w M < value w X := by
  by_contra! no
  exact h.hard (.inl (fun X deg => no X deg))

theorem Critical.wide {G : Graph n m} (h : G.Critical k M w) :
    ¬ G.Narrow k w ∧ ∀ C : Finset (Fin n), C.card < k →
      ∃ i, 0 < w i ∧ (G.edge i).1 ∉ C ∧ (G.edge i).2 ∉ C := by
  refine ⟨fun t => h.hard (.inr (.inr t)),fun C small => ?_⟩
  by_contra! miss
  refine h.hard (.inr (.inl ⟨C,small,fun i hi => ?_⟩))
  by_cases a : (G.edge i).1 ∈ C
  · exact .inl a
  · exact .inr (miss i (lt_of_le_of_ne (h.nonneg i) (Ne.symm hi)) a)

end TriangleFree.Graph
