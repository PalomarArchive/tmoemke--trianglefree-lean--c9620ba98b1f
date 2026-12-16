-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftConformalBase

@[expose] public section

/-! A partition of the symmetric difference into nonempty, jointly exchangeable
sets of edges. Every set has a small degree change pointing from X to Y
at each vertex, with no change wherever the original degrees agree. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} {G : Graph n m} {T : Finset G.Page} {X Y : Word m}
    {B C : Finset (Finset (Fin m))}

structure Conformal (G : Graph n m) (T : Finset G.Page) (X Y : Word m)
    (C : Finset (Finset (Fin m))) : Prop where
  cover : C.biUnion id = changesOn X Y univ
  nonempty : ∀ U ∈ C, U.Nonempty
  separate : Set.PairwiseDisjoint (C : Set (Finset (Fin m))) id
  small : ∀ U ∈ C, Forest.Step (∑ e ∈ U, G.edgeShift X Y e) ∧
    Forest.EvenStep (∑ e ∈ U, G.edgeShift X Y e) ∧
    Forest.Fits (∑ e ∈ U, G.edgeShift X Y e) (G.degree X - G.degree Y)
  safe : ∀ F ⊆ C, G.Avoids T (patch X Y (F.biUnion id)) ∧ G.Avoids T (patch Y X (F.biUnion id))

theorem Packets.conformal (h : G.Packets T X Y B) : ∃ C, G.Conformal T X Y C := by
  let d := fun u : ↥B => ∑ e ∈ u.val, G.edgeShift X Y e
  obtain ⟨Q,p,fit⟩ := Forest.Fuse.round (d := d) (fun u => h.small u.val u.property)
  let C := (Q.image (regroup X Y)).erase ∅
  have sub : C ⊆ Q.image (regroup X Y) := erase_subset _ _
  refine ⟨C,?_,?_,?_,?_,?_⟩
  · ext e
    constructor
    · intro he
      obtain ⟨U,hu,eu⟩ := mem_biUnion.mp he
      obtain ⟨D,_,rfl⟩ := mem_image.mp (sub hu)
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp eu).2⟩
    · intro he
      have hh : e ∈ B.biUnion id := by rw [h.cover]; exact mem_univ _
      obtain ⟨u,hu,eu⟩ := mem_biUnion.mp hh
      let i : ↥B := ⟨u,hu⟩
      have hi : i ∈ Q.biUnion id := by rw [p.cover]; exact mem_univ _
      obtain ⟨D,hd,di⟩ := mem_biUnion.mp hi
      have em : e ∈ regroup X Y D :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,di,eu⟩,(mem_filter.mp he).2⟩
      have ne : (regroup X Y D).Nonempty := ⟨e,em⟩
      exact mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨ne.ne_empty,mem_image_of_mem _ hd⟩,em⟩
  · exact fun _ hu => nonempty_iff_ne_empty.mpr (mem_erase.mp hu).1
  · intro U hu V hv ne
    obtain ⟨D,hd,rfl⟩ := mem_image.mp (sub hu)
    obtain ⟨E,he,rfl⟩ := mem_image.mp (sub hv)
    exact h.regroup_disjoint (p.separate hd he (fun eq => ne (congrArg _ eq)))
  · intro U hu
    obtain ⟨D,hd,rfl⟩ := mem_image.mp (sub hu)
    refine ⟨?_,G.mark_even _ _ _,?_⟩
    · rw [h.regroup_sum]
      exact p.short _ hd
    · rw [h.regroup_sum,← h.total]
      exact fit _ hd
  · intro F hf
    rw [regroup_select X Y (hf.trans sub)]
    exact h.regroup_safe _

theorem PacketLaw.conformal (law : G.PacketLaw T) (X Y : Word m)
    (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (x : G.Avoids T X) (y : G.Avoids T Y) : ∃ C, G.Conformal T X Y C := by
  obtain ⟨_,p⟩ := law X Y a b x y
  exact p.conformal

theorem Conformal.sum_mark (h : G.Conformal T X Y C) {F : Finset (Finset (Fin m))}
    (sub : F ⊆ C) :
    (∑ e ∈ F.biUnion id, G.edgeShift X Y e) = ∑ U ∈ F, ∑ e ∈ U, G.edgeShift X Y e :=
  sum_biUnion (fun _ hu _ hv ne => h.separate (sub hu) (sub hv) ne)

theorem Conformal.total (h : G.Conformal T X Y C) :
    (∑ U ∈ C, ∑ e ∈ U, G.edgeShift X Y e) = G.degree X - G.degree Y := by
  rw [← h.sum_mark (Subset.refl C),h.cover,sum_changesOn,mark_total]

end TriangleFree.Graph
