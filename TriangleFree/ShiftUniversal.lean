-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnSparse
public import TriangleFree.TurnCommon
public import TriangleFree.TurnToGuard
public import TriangleFree.ShiftDense
public import TriangleFree.ShiftAssemble
public import TriangleFree.ShiftRegions

@[expose] public section

/-! Simultaneous switching for arbitrary prescribed triangle families.
Each triangle of the two-colour union belongs to one edge region. In a
dense region the total shift is small. A sparse one can be split using
the turn cover. An edge in no triangle is a region by itself. -/
namespace TriangleFree.Graph
open Visible Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {T : Finset G.Page} {X Y : Word m}

theorem area_packets (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (hx : G.Avoids T X) (hy : G.Avoids T Y) (A : Finset (Fin n)) :
    G.LocalPackets T X Y (G.area X Y A) := by
  let R := G.unionAdj X Y
  let S := component R A
  by_cases sparse : mass (Link R A) S S + 4 ≤ 4 * S.card
  case neg => exact single_region hx hy (G.dense_step a b A sparse)
  let F := (T.filter fun K => Reach R A K.sites).image fun K => K.sites
  have inside : ∀ B ∈ F, Reach R A B := by
    intro B h
    obtain ⟨K,hK,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hK).2
  have thin (Z : Word m) (cap : ∀ v, G.degree Z v ≤ 2) (safe : G.Avoids T Z) :
      Turn.Slim (G.paint Z) F := by
    refine ⟨G.paint_symm Z,G.slim_paint cap,?_⟩
    intro x y z h
    obtain ⟨K,hK,e⟩ := mem_image.mp h
    exact K.sites_safe (safe _ (mem_filter.mp hK).1) e
  have inc : ∀ x y, Turn.Edge F x y → R x y := by
    rintro x y ⟨ne,B,hB,xB,yB⟩
    exact (inside B hB).end_tri.sub xB yB ne
  obtain ⟨r,use,hit,anti⟩ := Turn.common_cover (thin X a hx) (thin Y b hy)
    (fun B h => (inside B h).end_tri.1) inc
    (fun _ sub p => Turn.sparse_cover (R := R) (A := A) sparse (fun B h => inside B (sub h)) p)
  obtain ⟨B,hB,sep,small,pair⟩ := G.turn_packets inside use hit anti
  refine ⟨B,hB,sep,small,fun K hK present sub => pair K ?_⟩
  exact mem_image.mpr ⟨K,mem_filter.mpr ⟨hK,K.reached present sub⟩,rfl⟩

theorem zone_packets (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (hx : G.Avoids T X) (hy : G.Avoids T Y) (e : Fin m) :
    G.LocalPackets T X Y (G.zone X Y e) := by
  rw [zone]
  split
  · exact G.area_packets a b hx hy _
  · let r : Fin n → Fin m → Fin m → Prop := fun _ _ _ => False
    have empty : G.Guard X Y {e} r :=
      ⟨fun _ => ⟨fun h => h,fun h => h.elim,fun h => h.elim⟩,fun _ _ _ h => h.elim⟩
    exact single_region hx hy (empty.short (Guard.single G r e))

theorem packet_law (T : Finset G.Page) : G.PacketLaw T := by
  intro X Y a b hx hy
  let Z := univ.image (G.zone X Y)
  let index (e) : ↥Z := ⟨G.zone X Y e,mem_image.mpr ⟨e,mem_univ _,rfl⟩⟩
  apply packets_of_regions (fun i : ↥Z => i.val) (fun e => ⟨index e,G.mem_zone X Y e⟩)
  · rintro ⟨U,hU⟩ ⟨V,hV⟩ e hu hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hU
    obtain ⟨v,_,rfl⟩ := mem_image.mp hV
    exact Subtype.ext ((G.zone_refl hu).symm.trans (G.zone_refl hv))
  · rintro ⟨U,hU⟩
    obtain ⟨e,_,rfl⟩ := mem_image.mp hU
    exact G.zone_packets a b hx hy e
  · intro K _ present
    obtain ⟨i,j,k,_,edges⟩ := K.property
    have sub := K.in_area present
    refine ⟨index i,?_⟩
    change K.val ⊆ G.zone X Y i
    rw [G.zone_eq (K.sites_tri present) (sub (by simp [edges]))]
    exact sub

end TriangleFree.Graph
