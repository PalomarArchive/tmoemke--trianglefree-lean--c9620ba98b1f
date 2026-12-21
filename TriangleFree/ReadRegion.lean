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

/-- The first center costs at most 25 stars. Visiting a neighboring
center afterwards costs at most 13, since the common edge has been read. -/
theorem region_bound (h : G.Short M N) (hm : G.Feasible M) (hn : G.Feasible N)
    (U V : Finset (Fin n)) :
    (G.region M N U V).card ≤ 77 * U.card + 25 * V.card := by
  let A := G.around M N
  let D := G.nearby M N
  have root (u : Fin n) : (A u).card ≤ 25 := by
    have step := h.around_step hm hn u ∅
    simp only [biUnion_empty,sdiff_empty] at step
    exact step.trans (by have := G.nearby_card hm hn u
                         have := card_insert_le u (G.nearby M N u)
                         omega)
  have child (u v : Fin n) (hv : v ∈ D u) : (A v \ A u).card ≤ 13 := by
    have hu : u ∈ D v := by
      have := G.mem_nearby.mp hv
      apply G.mem_nearby.mpr
      rwa [unionAdj,G.paint_symm M v u,G.paint_symm N v u]
    have step := h.around_step hm hn v {u}
    simp only [singleton_biUnion,sdiff_singleton_eq_erase] at step
    have va : v ∈ A u := mem_insert_of_mem (mem_union_left _ hv)
    have cover : ({u} : Finset _) ⊆ A u := singleton_subset_iff.mpr (mem_insert_self ..)
    have size : (D v).card ≤ 4 := G.nearby_card hm hn v
    rw [insert_sdiff_of_mem _ va] at step
    apply step.trans
    have le := card_le_card (sdiff_subset_sdiff (Subset.refl (D v)) cover)
    rw [sdiff_singleton_eq_erase] at le
    change (D v \ A u).card + 10 * (((D v).erase u).card / 2) ≤ 13
    have := card_erase_of_mem hu
    omega
  have hub (u : Fin n) : (A u ∪ (D u).biUnion A).card ≤ 77 := by
    rw [union_comm,← card_sdiff_add_card]
    have sub : (D u).biUnion A \ A u ⊆ (D u).biUnion (fun v => A v \ A u) := by
      intro i hi
      obtain ⟨inc,avoid⟩ := mem_sdiff.mp hi
      obtain ⟨v,hv,vi⟩ := mem_biUnion.mp inc
      exact mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨vi,avoid⟩⟩
    have bound := card_biUnion_le_card_mul (D u) (fun v => A v \ A u) 13 (child u)
    apply (Nat.add_le_add ((card_le_card sub).trans bound) (root u)).trans
    have : (D u).card ≤ 4 := G.nearby_card hm hn u
    omega
  rw [region,centers,union_biUnion,union_biUnion,biUnion_biUnion,
      union_right_comm,← biUnion_union,Nat.mul_comm 77,Nat.mul_comm 25]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_biUnion_le_card_mul _ _ 77 (fun u _ => hub u))
    (card_biUnion_le_card_mul _ A 25 (fun v _ => root v)))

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
