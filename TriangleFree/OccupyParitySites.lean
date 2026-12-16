-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyParityBase

@[expose] public section

/-!
Only the groups of size two become parity sites. Empty groups impose
no constraint and singletons remain individual coordinates.
-/
namespace TriangleFree.Occupy
open Finset ParitySites
variable {m : ℕ} {B : Finset (Finset (Fin m))} {X Y A : Word m} {i j : Fin m}

abbrev Blocks (B : Finset (Finset (Fin m))) := B.filter fun U => U.card = 2

theorem site_exists (U : ↥(Blocks B)) :
    ∃ s : ParitySite m, U.val = {s.i,s.j} := by
  obtain ⟨i,j,h,eq⟩ := card_eq_two.mp (mem_filter.mp U.property).2
  exact ⟨⟨i,j,h,false⟩,eq⟩

noncomputable def site (U : ↥(Blocks B)) := Classical.choose (site_exists U)

theorem site_eq (U : ↥(Blocks B)) : U.val = {(site U).i,(site U).j} :=
  Classical.choose_spec (site_exists U)

noncomputable def sites (B : Finset (Finset (Fin m))) :=
  (Blocks B).attach.toList.map (fun U => site (B := B) U)

theorem site_in (U : ↥(Blocks B)) : site U ∈ sites B :=
  List.mem_map.mpr ⟨U,by simp,rfl⟩

theorem sites_in {s : ParitySite m} (hs : s ∈ sites B) : {s.i,s.j} ∈ B := by
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp hs
  rw [← site_eq]
  exact (mem_filter.mp U.property).1

theorem sites_apart (sep : Set.PairwiseDisjoint (B : Set (Finset (Fin m))) id) :
    (sites B).Pairwise ParitySite.Apart := by
  unfold sites
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _))
  intro U V ne
  have dis : Disjoint U.val V.val :=
    sep (mem_filter.mp U.property).1 (mem_filter.mp V.property).1 (fun e => ne (Subtype.ext e))
  rw [site_eq U,site_eq V] at dis
  have h := Finset.disjoint_left.mp dis
  exact ⟨fun e => h (a := (site U).i) (by simp) (by simp [e]),
    fun e => h (a := (site U).i) (by simp) (by simp [e]),
    fun e => h (a := (site U).j) (by simp) (by simp [e]),
    fun e => h (a := (site U).j) (by simp) (by simp [e])⟩

theorem sites_single (sep : Set.PairwiseDisjoint (B : Set (Finset (Fin m))) id)
    (one : {i} ∈ B) : Outside (sites B) i := by
  intro s hs
  have ne : ({i} : Finset (Fin m)) ≠ {s.i,s.j} := by
    intro h
    have := congrArg Finset.card h
    rw [card_singleton,card_pair s.distinct] at this
    contradiction
  have dis : Disjoint ({i} : Finset _) {s.i,s.j} := sep one (sites_in hs) ne
  simpa using Finset.disjoint_left.mp dis (mem_singleton_self _)

theorem sites_differ (cover : ∀ a, a ∈ B.biUnion id ↔ X a ≠ Y a)
    (s : ParitySite m) (hs : s ∈ sites B) : X s.i ≠ Y s.i ∧ X s.j ≠ Y s.j := by
  exact ⟨(cover _).mp (mem_biUnion.mpr ⟨_,sites_in hs,by simp⟩),
    (cover _).mp (mem_biUnion.mpr ⟨_,sites_in hs,by simp⟩)⟩

theorem sites_common (cover : ∀ a, a ∈ B.biUnion id ↔ X a ≠ Y a)
    (eq : X i = Y i) : Outside (sites B) i := by
  intro s hs
  obtain ⟨u,v⟩ := sites_differ cover s hs
  exact ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩

theorem sites_partner (cover : ∀ a, a ∈ B.biUnion id ↔ X a ≠ Y a)
    (small : ∀ U ∈ B, U.card ≤ 2) (oj : Outside (sites B) j) (ne : X j ≠ Y j) :
    {j} ∈ B := by
  obtain ⟨U,hU,hj⟩ := mem_biUnion.mp ((cover j).mpr ne)
  change j ∈ U at hj
  have le : U.card ≤ 1 := by
    by_contra! h
    let V : ↥(Blocks B) := ⟨U,mem_filter.mpr ⟨hU,le_antisymm (small U hU) h⟩⟩
    change j ∈ V.val at hj
    rw [site_eq V] at hj
    obtain ⟨a,b⟩ := oj _ (site_in V)
    simp [a,b] at hj
  have eq : {j} = U := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
    (by simpa using le)
  rwa [eq]

theorem sites_same (apart : (sites B).Pairwise ParitySite.Apart)
    (small : ∀ U ∈ B, U.card ≤ 2) (oi : Outside (sites B) i) (oj : Outside (sites B) j)
    (eq : project (sites B) A = flip (project (sites B) X) i j)
    (U : Finset (Fin m)) (hU : U ∈ B) (a : Fin m) (ha : a ∈ U) (b : Fin m) (hb : b ∈ U) :
    A a ≠ X a ↔ A b ≠ X b := by
  by_cases h : U.card ≤ 1
  · rw [card_le_one.mp h a ha b hb]
  let V : ↥(Blocks B) := ⟨U,mem_filter.mpr ⟨hU,le_antisymm (small U hU) (by omega)⟩⟩
  have swap := not_congr (agree_pair apart oi oj eq (site V) (site_in V))
  change a ∈ V.val at ha
  change b ∈ V.val at hb
  rw [site_eq V,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rfl
  · exact swap
  · exact swap.symm
  · rfl

end TriangleFree.Occupy
