-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadGrow

@[expose] public section

namespace TriangleFree.Graph
open Visible Query Query.Probe Finset
open scoped Classical
variable {n m k d : ℕ} (G : Graph n m) {M N : Word m}
    {U V : Finset (Fin n)} {s z : Record (Fin n) (Star m)}

/-- Read every site of U, its union neighbors, and the explicit sites V.
A book takes U equal to its two hubs. A vertex or a triangle uses V alone. -/
noncomputable def centers (M N : Word m) (U V : Finset (Fin n)) : Finset (Fin n) :=
  U ∪ V ∪ U.biUnion (G.nearby M N)

noncomputable def region (M N : Word m) (U V : Finset (Fin n)) : Finset (Fin n) :=
  (G.centers M N U V).biUnion (G.around M N)

theorem centers_bound (hm : G.Feasible M) (hn : G.Feasible N) (U V : Finset (Fin n)) :
    (G.centers M N U V).card ≤ 5 * U.card + V.card := by
  refine le_trans (card_union_le _ _) ?_
  have h := card_biUnion_le_card_mul U (G.nearby M N) 4 (fun v _ => G.nearby_card hm hn v)
  have := card_union_le U V
  omega

theorem region_bound (h : G.Short M N) (hm : G.Feasible M) (hn : G.Feasible N)
    (U V : Finset (Fin n)) : (G.region M N U V).card ≤ (5 * U.card + V.card) * 113 :=
  (card_biUnion_le_card_mul _ (G.around M N) 113 (fun v _ => h.around_bound hm hn v)).trans
    (Nat.mul_le_mul_right _ (G.centers_bound hm hn U V))

theorem region_mono (M : Word m) (U V : Finset (Fin n)) :
    Monotone (fun s : Record (Fin n) (Star m) => G.region M (reported s) U V) := by
  intro s z sub i hi
  obtain ⟨v,hv,ai⟩ := mem_biUnion.mp hi
  refine mem_biUnion.mpr ⟨v,?_,G.around_mono M v sub ai⟩
  refine mem_union.mpr ((mem_union.mp hv).imp_right fun h => ?_)
  obtain ⟨u,hu,near⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨u,hu,G.nearby_mono M u sub near⟩

theorem in_region {v i : Fin n} (hv : v ∈ G.centers M N U V) (hi : i ∈ G.around M N v) :
    i ∈ G.region M N U V := mem_biUnion.mpr ⟨v,hv,hi⟩

theorem region_stable (sub : s ⊆ z) (coh : Coherent z) (ok : G.starOK z)
    (done : ∀ i ∈ G.region M (reported s) U V, innerQuery s i) :
    G.centers M (reported z) U V = G.centers M (reported s) U V ∧
    (∀ v ∈ G.centers M (reported s) U V, G.around M (reported z) v = G.around M (reported s) v) ∧
    G.region M (reported z) U V = G.region M (reported s) U V := by
  have eq : G.centers M (reported z) U V = G.centers M (reported s) U V := by
    unfold centers
    congr 1
    apply biUnion_congr rfl
    intro v hv
    have mem : v ∈ G.centers M (reported s) U V := mem_union_left _ (mem_union_left _ hv)
    exact G.nearby_stable M v sub coh ok (done v (G.in_region mem (mem_insert_self ..)))
  have same (v) (hv : v ∈ G.centers M (reported s) U V) :=
    G.around_stable M v sub coh ok (fun i hi => done i (G.in_region hv hi))
  refine ⟨eq,same,?_⟩
  rw [region,region,eq]
  exact biUnion_congr rfl same

end TriangleFree.Graph
