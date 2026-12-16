-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ScenarioScreen
public import TriangleFree.ScenarioSum
public import TriangleFree.ScenarioRates

@[expose] public section

/-! A sum of systems indexed by two signed unit changes. The test
budget is unchanged. The new variables keep the different degree
profiles separate until the final sum. -/
namespace TriangleFree.Graph
open Query Forest Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m} {p : Profile n} {y : Vec m}

noncomputable abbrev profileDim (n m k : ℕ) :=
  Fintype.card (Profile n) * (m + starDim n m k)

noncomputable abbrev profileRows (n m k : ℕ) :=
  Fintype.card (Profile n) * starRows n m k + (m+m)

noncomputable def profileSystem (k : ℕ) (M : Word m) :
    Lift m (profileDim n m k) (profileRows n m k) := Lift.bundle (G.degreeBlock M k)

theorem profile_size (n m k : ℕ) :
    profileDim n m k ≤ (2*n+1)^2 * (m + (n * ((m+1)^4 * 4 * 3^8) + 1)^k) ∧
    profileRows n m k = (2*n+1)^2 * ((2+2*n)*starDim n m k + 2*m) + 2*m := by
  rw [profileDim,profileRows,profile_card,star_rows_eq]
  exact ⟨Nat.mul_le_mul_left _ (Nat.add_le_add_left (star_dim_bound n m k) _),by ring⟩

theorem profile_include (h : (G.degreeBlock M k p).Projects y) :
    (G.profileSystem k M).Projects y := by
  apply (Lift.bundle_iff _ _).mpr
  refine ⟨fun i => if i = p then y else 0,fun i => ?_,by simp⟩
  dsimp only
  split
  · subst i; exact h
  · exact (G.degreeBlock M k i).closed.zero

theorem profile_mono (hk : 0 < k) (h : G.cone M (G.profileSystem k M) y) :
    G.cone M (G.system k M) y := by
  obtain ⟨x,all,eq⟩ := (Lift.bundle_iff _ _).mp h.2
  exact ⟨h.1,eq.symm ▸ G.degreeBlock_sum hk all⟩

theorem profile_gain (hk : 3 ≤ k) {P : Law (Fin n) (Star m) k}
    (h : Sound (G.starSpec (G.Fixed M p)) P) (v : Fin n) :
    dot (G.incidence v) (gain (G.starSpec (G.Fixed M p)) M P.mass) = -p.shift v := by
  rw [G.gain_degree hk h v (G.degree M v - p.shift v) ?_]
  · ring
  · intro a ha
    exact (h _ (by rw [card_singleton]; omega) ha).2.degree _ _ (mem_singleton_self _)

theorem profile_bound {w : Vec m} (hk : 0 < k)
    (test : ∀ q : Profile n, ∀ P : Law (Fin n) (Star m) k,
      Sound (G.starSpec (G.Fixed M q)) P →
        dot w (gain (G.starSpec (G.Fixed M q)) M P.mass) ≤ 0)
    (h : (G.profileSystem k M).Projects y) : dot w y ≤ 0 := by
  obtain ⟨x,all,rfl⟩ := (Lift.bundle_iff _ _).mp h
  have eq : dot w (∑ q, x q) = ∑ q, dot w (x q) := by
    simp only [dot,Finset.sum_apply,mul_sum]
    rw [sum_comm]
  rw [eq]
  exact sum_nonpos fun q _ => Query.bound (D := G.starSpec (G.Fixed M q)) hk (test q) (all q)

end TriangleFree.Graph
