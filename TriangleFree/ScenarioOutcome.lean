-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ScenarioExtension

@[expose] public section

/-! Any violation for the refined matrix occurs already in one
degree profile. The objective and priced forest can still be fixed
before the profile and the law. -/
namespace TriangleFree.Graph
open Query Forest Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m}

def ProfileTest (k : ℕ) (M : Word m) : Prop :=
  ∀ (w : Vec m) (T : Finset G.Page), G.Critical k M w → T.Nonempty →
    (Forest.Model.mk (vacuous n) T w).Ready → G.PricedForest M w T →
    ∀ (p : Profile n) (P : Law (Fin n) (Star m) k),
      Sound (G.starSpec (G.Fixed M p)) P →
        dot w (gain (G.starSpec (G.Fixed M p)) M P.mass) ≤ 0

theorem profile_conditions (hm : G.Feasible M) (hk : 3 ≤ k) (test : G.ProfileTest k M) :
    G.Conditions M (G.profileSystem k M) := by
  have pos : 0 < k := by omega
  refine ⟨G.profile_extends hm pos,fun w best _ _ y hy => ?_⟩
  refine supports_of_rich (G.localRows_valid hk (G.profile_mono pos hy)) ?_ w best
  intro a ba rich
  by_contra! high
  have hard := G.critical_of_positive ba rich high
  obtain ⟨T,ne,ready,h⟩ := hard.forest
  exact high.not_ge (G.profile_bound pos (test a T hard ne ready h) hy.2)

theorem profile_exact_iff (hm : G.Feasible M) (hk : 3 ≤ k) :
    Exact G.family M (G.cone M (G.profileSystem k M)) ↔ G.ProfileTest k M := by
  refine ⟨?_,fun h => exact_at ((G.mem_family _).mpr hm) (G.profile_conditions hm hk h)⟩
  intro exactness w _ crit _ _ _ p P sound
  have mem := G.fixed_law hm (by omega : 1 < k) sound
  obtain ⟨μ,nn,eq⟩ := (exactness _).mp ⟨mem.1,G.profile_include mem.2⟩
  rw [eq,dot_mix]
  refine sum_nonpos fun X hx => mul_nonpos_of_nonneg_of_nonpos (nn X hx) ?_
  rw [dot_diff]
  exact sub_nonpos.mpr (crit.best.2 X hx)

theorem profile_exact_of_system (hm : G.Feasible M) (hk : 0 < k)
    (h : Exact G.family M (G.cone M (G.system k M))) :
    Exact G.family M (G.cone M (G.profileSystem k M)) :=
  fun y => ⟨fun hy => (h y).mp (G.profile_mono hk hy),G.profile_forward hm hk⟩

theorem profile_complete (hm : G.Feasible M) (hk : 0 < k)
    (regime : (3 ≤ k ∧ ∀ i j l, ¬ G.Triangle i j l) ∨ G.WidthBelow k ∨ n ≤ k) :
    Exact G.family M (G.cone M (G.profileSystem k M)) :=
  G.profile_exact_of_system hm hk (exact_at ((G.mem_family _).mpr hm)
    (G.system_conditions hm hk regime))

theorem profile_matching (w : Vec m) (solve : Solver m) (hk : 3 ≤ k)
    (test : ∀ X, G.Feasible X → G.ProfileTest k X)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.profileSystem k X)) w (solve X)) :
    Best G.family w (optimize solve emptyWord (rounds m)) :=
  best_matching G w (G.profileSystem k) solve
    (fun X h => G.profile_conditions ((G.mem_family X).mp h) hk (test X ((G.mem_family X).mp h))) lp

theorem profile_factor (w : Vec m) (solve : Solver m) (hk : 3 ≤ k)
    (test : ∀ X, G.Feasible X → G.ProfileTest k X)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.profileSystem k X))
      (G.factorWeights w) (solve X)) :
    let X := optimize solve emptyWord (rounds m)
    (G.Factor X ∧ ∀ N, G.Factor N → value w N ≤ value w X) ∨ ¬ ∃ N, G.Factor N :=
  G.best_factor_or_infeasible (G.profile_matching _ solve hk test lp)

end TriangleFree.Graph
