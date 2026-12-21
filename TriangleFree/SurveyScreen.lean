-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SurveyClosed
public import TriangleFree.InspectData
public import TriangleFree.FilterSign
public import TriangleFree.FilterStar

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

/-- Test the size of every component, including those with unqueried
vertices. Only the balance tests require a covered component. -/
def checkGroups : Bool :=
  let N := scanN s
  let ts := G.checkTriangles M N
  scanAll ts fun A =>
    let data := seedData ts A
    decide (data.1.card ≤ 13) && G.checkGroup s data.2 data.1 M N

theorem checkGroups_iff (coh : Query.Coherent s) :
    G.checkGroups M s = true ↔
      (∀ A, Tri (G.unionAdj M (reported s)) A →
        (component (G.unionAdj M (reported s)) A).card ≤ 13) ∧
      G.Paired M s ∧ G.netOK M s ∧ G.zeroOK M s := by
  simp only [checkGroups,scanAll_iff,scanN_eq,G.seedData_eq,G.mem_checkTriangles,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro test
    have facts (A) (ha : Tri (G.unionAdj M (reported s)) A) := by
      obtain ⟨small,group⟩ := test A ha
      rw [G.checkComp_eq small] at group
      exact (G.checkGroup_iff s _ M _ coh (G.checkLink_eq small)).mp group
    refine ⟨fun A ha => ?_,fun A ha covered => ((facts A ha).1 covered).1,
      fun A ha covered => ((facts A ha).1 covered).2,fun A ha => (facts A ha).2⟩
    rw [← G.checkComp_eq (test A ha).1]
    exact (test A ha).1
  rintro ⟨bound,pair,net,bal⟩ A ha
  have small := (card_le_card (G.checkComp_sub M (reported s) A)).trans (bound A ha)
  refine ⟨small,?_⟩
  rw [G.checkComp_eq small]
  exact (G.checkGroup_iff s _ M _ coh (G.checkLink_eq small)).mpr
    ⟨fun cl => ⟨pair A ha cl,net A ha cl⟩,bal A ha⟩

/-- Decide the entire bounded test from its supplied entries. -/
def accept : Bool :=
  checkCoherent s && G.checkStar s && G.checkSign (G.double M) s &&
    G.checkBranches M (scanN s) && G.checkGroups M s

theorem accept_iff : G.accept M s = true ↔ (G.starSpec (G.Screen M)).legal s := by
  simp only [accept,Bool.and_eq_true,checkCoherent_iff,G.checkStar_iff,G.checkSign_iff,
    G.checkBranches_iff,scanN_eq]
  constructor
  · rintro ⟨⟨⟨⟨coh,star⟩,signed⟩,tips⟩,groups⟩
    obtain ⟨bound,pair,net,bal⟩ := (G.checkGroups_iff M s coh).mp groups
    exact ⟨coh,star,signed,⟨tips,bound⟩,pair,net,bal⟩
  rintro ⟨coh,star,signed,short,pair,net,bal⟩
  exact ⟨⟨⟨⟨coh,star⟩,signed⟩,short.tips⟩,
    (G.checkGroups_iff M s coh).mpr ⟨short.bound13,pair,net,bal⟩⟩

end TriangleFree.Graph
