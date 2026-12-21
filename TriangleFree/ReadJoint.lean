-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadChart
public import TriangleFree.ComparePairs

@[expose] public section

namespace TriangleFree.Graph
open Visible Query Query.Probe Finset
open scoped Classical
variable {n m k d : ℕ} (G : Graph n m) {M N : Word m}
    {U V : Finset (Fin n)} {s z : Record (Fin n) (Star m)}

variable {G} {L : Law (Fin n) (Star m) k} {v : Fin n}

noncomputable def localStars (G : Graph n m) (M : Word m) (v : Fin n)
    (s : Record (Fin n) (Star m)) : Record (Fin n) (Star m) :=
  s.filter (fun p => p.1 ∈ G.around M (reported s) v)

/-- Exact equality of the local star data. It includes the signs,
slack and second-copy answers on the entire neighborhood. -/
theorem Completed.local_eq (c : G.Completed M U V s z) (hv : v ∈ G.centers M (reported s) U V) :
    G.localStars M v s = G.localStars M v z := by
  unfold localStars
  rw [c.equal v hv]
  ext p
  simp only [mem_filter]
  refine ⟨fun h => ⟨c.inside h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  have mem := G.in_region hv h.2
  rw [c.restriction]
  exact mem_filter.mpr ⟨h.1,by rw [c.whole]; exact mem⟩

theorem Completed.oriented (c : G.Completed M U V s z) (hv : v ∈ G.centers M (reported s) U V)
    {A : Finset (Fin n)} (ha : A ∈ G.through M (reported s) v) :
    (∀ i ∈ component (G.unionAdj M (reported s)) A, innerQuery s i) ∧ G.Oriented M A s := by
  refine ⟨fun i hi => c.closed i (G.in_region hv ?_), G.oriented_of_screen c.screens
    (G.mem_through.mp ha).1⟩
  exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨A,ha,hi⟩))

variable (hm : G.Feasible M) (sound : Sound (G.starSpec (G.Screen M)) L)
    (hk : 462 ≤ k)
include hm sound hk

theorem chart_joint {U' V' : Finset (Fin n)} {x y : Record (Fin n) (Star m)}
    (left : 77 * U.card + 25 * V.card ≤ 154) (right : 77 * U'.card + 25 * V'.card ≤ 154)
    (sz : z.card ≤ k) (pos : 0 < L.mass z)
    (a : (G.chart M U V 154).Reports x z) (b : (G.chart M U' V' 154).Reports y z) :
    ∃ r ⊆ z, r.card ≤ 308 ∧ 0 < L.mass r ∧ G.Completed M U V x r ∧ G.Completed M U' V' y r := by
  obtain ⟨r,sub,t,p,aa,bb⟩ := a.small_pair b (G.chart_depth ..) (G.chart_depth ..) sz pos
  exact ⟨r,sub,t,p,G.chart_complete hm sound (by omega) p (by omega) aa,
                   G.chart_complete hm sound (by omega) p (by omega) bb⟩

theorem chart_local_agree {U' V' : Finset (Fin n)} {x y : Record (Fin n) (Star m)}
    (left : 77 * U.card + 25 * V.card ≤ 154) (right : 77 * U'.card + 25 * V'.card ≤ 154)
    (sz : z.card ≤ k) (pos : 0 < L.mass z)
    (a : (G.chart M U V 154).Reports x z) (b : (G.chart M U' V' 154).Reports y z)
    (vx : v ∈ G.centers M (reported x) U V) (vy : v ∈ G.centers M (reported y) U' V') :
    G.localStars M v x = G.localStars M v y := by
  obtain ⟨_,_,_,_,c,h⟩ := chart_joint hm sound hk left right sz pos a b
  exact (c.local_eq vx).trans (h.local_eq vy).symm

/-- All functions of a common center's completed stars have identical
conditional integrals, including on histories of zero mass. -/
theorem chart_conditional (left : 77 * U.card + 25 * V.card ≤ 154) (hv : v ∈ U ∪ V)
    (small : s.card ≤ 154) (f : Record (Fin n) (Star m) → ℚ) :
    (G.chart M U V 154).act (f ∘ G.localStars M v) L.mass s =
    (G.chart M ∅ {v} 154).act (f ∘ G.localStars M v) L.mass s := by
  apply after_record L small (G.chart_depth ..) (G.chart_depth ..) (by omega)
  intro z hz pos x y a b
  exact congrArg f (chart_local_agree hm sound hk left (by simp) (by omega) pos a b
    (mem_union_left _ hv) (by simp [centers]))

end TriangleFree.Graph
