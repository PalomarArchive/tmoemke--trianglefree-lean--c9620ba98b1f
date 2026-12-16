-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftApply
public import TriangleFree.ShiftFuse

@[expose] public section

/-! Regroup the packets on the edges on which the two colours differ.
Edges of identical colour have zero shift and can be dropped from every swap. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} {G : Graph n m} {T : Finset G.Page} {X Y : Word m}
    {B : Finset (Finset (Fin m))}

def changesOn (X Y : Word m) (U : Finset (Fin m)) : Finset (Fin m) :=
  U.filter fun e => X e ≠ Y e

def regroup (X Y : Word m) {B : Finset (Finset (Fin m))} (D : Finset ↥B) :=
  changesOn X Y (D.biUnion Subtype.val)

theorem sum_changesOn (G : Graph n m) (X Y : Word m) (U : Finset (Fin m)) :
    (∑ e ∈ changesOn X Y U, G.edgeShift X Y e) = ∑ e ∈ U, G.edgeShift X Y e := by
  apply sum_subset (filter_subset _ _)
  intro e he h
  have eq : X e = Y e := by
    by_contra ne
    exact h (mem_filter.mpr ⟨he,ne⟩)
  funext v
  simp [edgeShift,eq]

theorem Packets.regroup_sum (h : G.Packets T X Y B) (D : Finset ↥B) :
    (∑ e ∈ regroup X Y D, G.edgeShift X Y e) =
      ∑ u ∈ D, ∑ e ∈ u.val, G.edgeShift X Y e := by
  rw [regroup,sum_changesOn]
  exact sum_biUnion (fun u _ v _ ne =>
    h.disjoint u.property v.property (fun e => ne (Subtype.ext e)))

theorem Packets.regroup_disjoint (h : G.Packets T X Y B) {D E : Finset ↥B}
    (dis : Disjoint D E) : Disjoint (regroup X Y D) (regroup X Y E) := by
  apply disjoint_left.mpr
  intro e hd he
  obtain ⟨u,hu,eu⟩ := mem_biUnion.mp (mem_filter.mp hd).1
  obtain ⟨v,hv,ev⟩ := mem_biUnion.mp (mem_filter.mp he).1
  by_cases eq : u.val = v.val
  · have eq' : u = v := Subtype.ext eq
    exact disjoint_left.mp dis hu (eq'.symm ▸ hv)
  exact disjoint_left.mp (h.disjoint u.property v.property eq) eu ev

theorem Packets.regroup_safe (h : G.Packets T X Y B) (D : Finset ↥B) :
    G.Avoids T (patch X Y (regroup X Y D)) ∧ G.Avoids T (patch Y X (regroup X Y D)) := by
  have sub : D.image Subtype.val ⊆ B := by
    intro W hW
    obtain ⟨u,_,rfl⟩ := mem_image.mp hW
    exact u.property
  have eq : (D.image Subtype.val).biUnion id = D.biUnion Subtype.val := by
    ext e
    simp
  have a : patch X Y (regroup X Y D) = patch X Y (D.biUnion Subtype.val) := by
    funext e
    by_cases he : X e = Y e <;> simp [regroup,changesOn,patch,he]
  have b : patch Y X (regroup X Y D) = patch Y X (D.biUnion Subtype.val) := by
    funext e
    by_cases he : X e = Y e <;> simp [regroup,changesOn,patch,he]
  rw [a,b,← eq]
  exact h.safe _ sub

theorem regroup_select (X Y : Word m) {Q : Finset (Finset ↥B)}
    {F : Finset (Finset (Fin m))} (sub : F ⊆ Q.image (regroup X Y)) :
    F.biUnion id = regroup X Y ((Q.filter fun D => regroup X Y D ∈ F).biUnion id) := by
  ext e
  constructor
  · intro he
    obtain ⟨U,hu,eu⟩ := mem_biUnion.mp he
    obtain ⟨D,hd,rfl⟩ := mem_image.mp (sub hu)
    obtain ⟨h,ne⟩ := mem_filter.mp eu
    obtain ⟨u,du,hue⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨u,mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,hu⟩,du⟩,hue⟩,ne⟩
  · intro he
    obtain ⟨h,ne⟩ := mem_filter.mp he
    obtain ⟨u,hu,eu⟩ := mem_biUnion.mp h
    obtain ⟨D,hd,du⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨_,(mem_filter.mp hd).2,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨u,du,eu⟩,ne⟩⟩

end TriangleFree.Graph
