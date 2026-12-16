-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnReplace
public import TriangleFree.TurnCoreBase

@[expose] public section

/-! A minimal failed cover cannot split along edge-disjoint families.
Thus a vertex set containing a triangle always has an extension by two
edges, until it contains every vertex used by the family. -/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}

theorem Proper.restrict {D : Family α} (h : Proper P F) (sub : D ⊆ F) : Proper P D := by
  have up {x y} : Edge D x y → Edge F x y := by
    rintro ⟨ne,A,t,u,v⟩
    exact ⟨ne,A,sub t,u,v⟩
  exact ⟨h.sym,fun _ e => h.size _ (sub e),fun _ _ _ e => h.mixed _ _ _ (sub e),
    fun _ _ _ _ a b c => h.cap _ _ _ _ (up a) (up b) (up c)⟩

theorem Proper.minimal (h : Proper P F) (fail : ¬ Cover P F) :
    ∃ D ⊆ F, Bad P D := by
  let L := F.powerset.filter fun D => ¬Cover P D
  obtain ⟨D,hd,minimal⟩ := L.exists_min_image card ⟨F,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),fail⟩⟩
  obtain ⟨p,q⟩ := mem_filter.mp hd
  have sub := mem_powerset.mp p
  refine ⟨D,sub,h.restrict sub,q,fun U smaller => ?_⟩
  by_contra no
  exact (card_lt_card smaller).not_ge (minimal U (mem_filter.mpr
    ⟨mem_powerset.mpr (smaller.1.trans sub),no⟩))

theorem Bad.connected (h : Bad P F) (U : Finset α)
    (start : ∃ B ∈ F, B ⊆ U) (incomplete : ¬ (F.biUnion id) ⊆ U) :
    ∃ x ∈ F.biUnion id, x ∉ U ∧ 2 ≤ (U.filter (Edge F x)).card := by
  let D := F.filter fun B => B ⊆ U
  have sub : D ⊂ F := by
    refine ⟨filter_subset _ _,fun hf => incomplete ?_⟩
    intro x hx
    obtain ⟨A,a,b⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hf a)).2 b
  obtain ⟨r,use,hit⟩ := h.less D sub
  by_contra none
  apply h.replace (fun A => ¬ A ⊆ U) ?_ r use.pairs (fun x y z k => (use.good x y z k).2)
  · intro x y z hr A ha out hx hy
    obtain ⟨_,inside⟩ := mem_filter.mp (use.good _ _ _ hr).1
    have xu := inside (show x ∈ ({x,y,z} : Finset α) by simp)
    have yu := inside (show y ∈ ({x,y,z} : Finset α) by simp)
    obtain ⟨w,hw,wo⟩ := not_subset.mp out
    have xy := (h.toProper.triple (sub.1 (use.good _ _ _ hr).1)).1
    apply none
    refine ⟨w,mem_biUnion.mpr ⟨A,ha,hw⟩,wo,one_lt_card.mpr ⟨x,?_,y,?_,xy⟩⟩
    · exact mem_filter.mpr ⟨xu,fun e => wo (e ▸ xu),A,ha,hw,hx⟩
    · exact mem_filter.mpr ⟨yu,fun e => wo (e ▸ yu),A,ha,hw,hy⟩
  · intro A ha a
    exact hit A (mem_filter.mpr ⟨ha,not_not.mp a⟩)
  · obtain ⟨B,hb,b⟩ := start
    exact ⟨B,hb,not_not.mpr b⟩

theorem Bad.high [Fintype α] (bad : Bad P F)
    (no_tip : ∀ ⦃x a b⦄, {x,a,b} ∈ F → (∀ y, Edge F x y → y=a ∨ y=b) → False)
    (x : α) (hx : x ∈ F.biUnion id) :
    3 ≤ (univ.filter (Edge F x)).card := by
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
  change x ∈ A at hx
  have card : (A.erase x).card = 2 := by rw [card_erase_of_mem hx,bad.size _ ha]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp card
  have t : {x,a,b} ∈ F := by rw [← eq,insert_erase hx]; exact ha
  have sub : A.erase x ⊆ univ.filter (Edge F x) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(ne_of_mem_erase hy).symm,A,ha,hx,mem_of_mem_erase hy⟩
  by_contra! h
  have full := eq_of_subset_of_card_le sub (by omega)
  apply no_tip t
  intro y e
  have mem : y ∈ univ.filter (Edge F x) := mem_filter.mpr ⟨mem_univ _,e⟩
  simpa only [← full, eq,mem_insert,mem_singleton] using mem

end TriangleFree.Turn
