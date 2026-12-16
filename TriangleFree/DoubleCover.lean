-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleMixture
public import TriangleFree.DoubleRead

@[expose] public section

/-! A cover of size strictly below the query budget yields one common
probability law on feasible matchings for all projected edge marginals.
This criterion uses arbitrary labels and arbitrary additional tests. -/
namespace TriangleFree.Graph
open Query
open scoped Classical

variable {n m k : ℕ} (G : Graph n m)
    {test : Finset (Fin n × Star m) → Prop} {M : Word m}
    (C : Finset (Fin n)) (cover : ∀ i, (G.edge i).1 ∈ C ∨ (G.edge i).2 ∈ C)
    (small : C.card < k) (P : Law (Fin n) (Star m) k) (sound : Sound (G.starSpec test) P)
include cover small sound

theorem cover_mix (hm : G.Feasible M) :
    ∃ μ : Word m → ℚ, (∀ X ∈ G.family, 0 ≤ μ X) ∧ (∑ X ∈ G.family, μ X) = 1 ∧
      gain (G.starSpec test) M P.mass = mix G.family M μ := by
  apply P.gain_mix _ ((G.mem_family M).mpr hm) C small
  intro s hs pos reps
  have meet (i : Fin m) : ∃ u a, (u,a) ∈ s ∧ ((G.edge i).1 = u ∨ (G.edge i).2 = u) := by
    rcases cover i with h|h
    · obtain ⟨a,ha⟩ := reps _ h
      exact ⟨_,a,ha,Or.inl rfl⟩
    · obtain ⟨a,ha⟩ := reps _ h
      exact ⟨_,a,ha,Or.inr rfl⟩
  refine ⟨reported s, (G.mem_family _).mpr (G.reported_feasible P sound hs meet pos), ?_⟩
  intro i a pa
  apply Bool.eq_iff_iff.mpr
  rw [G.reported_answer P sound hs meet _ a pa i (.inl rfl)]
  simp only [starSpec, decide_eq_true_eq]

theorem cover_bound (w : Vec m) (best : Best G.family w M) :
    dot w (gain (G.starSpec test) M P.mass) ≤ 0 := by
  obtain ⟨μ,pos,_,eq⟩ := G.cover_mix C cover small P sound ((G.mem_family _).mp best.1)
  rw [eq, dot_mix]
  apply Finset.sum_nonpos
  intro X hx
  rw [dot_diff]
  exact mul_nonpos_of_nonneg_of_nonpos (pos X hx) (sub_nonpos.mpr (best.2 X hx))

end TriangleFree.Graph
