-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexStars
public import TriangleFree.EntryMatrix

@[expose] public section

/-! The explicit generator inherits the coefficient bound and the geometric
meaning of the star system, independent of the order of its tables. -/
namespace TriangleFree
variable {n m k : ℕ}

theorem Lift.Reindex.entries {d r d' r' : ℕ} {L : Lift m d r} {K : Lift m d' r'}
    (h : L.Reindex K)
    (bound : (∀ i j, SmallEntry k (K.edgeRow i j)) ∧ (∀ i j, SmallEntry k (K.auxRow i j))) :
    (∀ i j, SmallEntry k (L.edgeRow i j)) ∧ (∀ i j, SmallEntry k (L.auxRow i j)) := by
  obtain ⟨ρ,σ,e,a⟩ := h
  exact ⟨fun i j => by rw [e]; exact bound.1 (ρ i) j,
    fun i j => by rw [a]; exact bound.2 (ρ i) (σ j)⟩

namespace Graph
variable (G : Graph n m) {M : Word m} {accept : Finset (Fin n × Star m) → Bool}
    (exactly : ∀ s, s.card ≤ k → (accept s = true ↔ (G.starSpec (G.Screen M)).legal s))

include exactly

theorem indexed_entries (hk : 0 < k) :
    (∀ i j, SmallEntry k ((G.indexedLift M k accept).edgeRow i j)) ∧
    (∀ i j, SmallEntry k ((G.indexedLift M k accept).auxRow i j)) :=
  (G.indexed_reindex exactly).entries (G.system_entries M hk)

theorem indexed_cone (y : Vec m) :
    G.cone M (G.indexedLift M k accept) y ↔ G.cone M (G.system k M) y :=
  and_congr_right' (G.indexed_projects exactly y)

theorem indexed_conditions :
    G.Conditions M (G.indexedLift M k accept) ↔ G.Conditions M (G.system k M) := by
  have extend : (G.indexedLift M k accept).Extends G.family M ↔
      (G.system k M).Extends G.family M := by
    simp only [Lift.Extends,G.indexed_projects exactly]
  exact ⟨fun h => ⟨extend.mp h.extend,
      fun w a b c y hy => h.compare w a b c y ((G.indexed_cone exactly y).mpr hy)⟩,
    fun h => ⟨extend.mpr h.extend,
      fun w a b c y hy => h.compare w a b c y ((G.indexed_cone exactly y).mp hy)⟩⟩

end Graph
end TriangleFree
