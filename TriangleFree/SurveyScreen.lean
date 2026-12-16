-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SurveyClosed
public import TriangleFree.InspectData
public import TriangleFree.FilterSign
public import TriangleFree.FilterStar
public import TriangleFree.FilterRigid
public import TriangleFree.FilterSquare

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

def checkGroups : Bool :=
  let N := scanN s
  let ts := G.checkTriangles M N
  scanAll ts fun A =>
    let data := seedData ts A
    G.checkGroup s data.2 data.1 M N

theorem checkGroups_iff (coh : Query.Coherent s) (h : G.Short M (reported s)) :
    G.checkGroups M s = true ↔ G.Paired M s ∧ G.netOK M s ∧ G.zeroOK M s := by
  simp only [checkGroups,scanAll_iff,scanN_eq,G.seedData_eq,G.mem_checkTriangles,G.checkComp_eq h]
  constructor
  · intro test
    have facts := fun A ha =>
      (G.checkGroup_iff s _ M _ coh (G.checkLink_eq h A)).mp (test A ha)
    exact ⟨fun A ha covered => ((facts A ha).1 covered).1,
      fun A ha covered => ((facts A ha).1 covered).2,fun A ha => (facts A ha).2⟩
  rintro ⟨pair,net,bal⟩ A ha
  exact (G.checkGroup_iff s _ M _ coh (G.checkLink_eq h A)).mpr
    ⟨fun cl => ⟨pair A ha cl,net A ha cl⟩,bal A ha⟩

/-- Decide the entire bounded test from its supplied entries. Check the
branching and path length restrictions before searching components. -/
def accept : Bool :=
  checkCoherent s && G.checkStar s && G.checkSign (G.double M) s &&
    G.checkShort M (scanN s) && G.checkRigid M s && G.checkGroups M s && G.checkSquare M s

theorem accept_iff : G.accept M s = true ↔ (G.starSpec (G.Screen M)).legal s := by
  simp only [accept,Bool.and_eq_true,checkCoherent_iff,G.checkStar_iff,G.checkSign_iff,
    G.checkShort_iff,scanN_eq,G.checkRigid_iff,G.checkSquare_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨coh,star⟩,signed⟩,short⟩,rigid⟩,groups⟩,square⟩
    obtain ⟨pair,net,bal⟩ := (G.checkGroups_iff M s coh short).mp groups
    exact ⟨coh,star,signed,short,rigid,pair,net,bal,square⟩
  rintro ⟨coh,star,signed,short,rigid,pair,net,bal,square⟩
  exact ⟨⟨⟨⟨⟨⟨coh,star⟩,signed⟩,short⟩,rigid⟩,
    (G.checkGroups_iff M s coh short).mpr ⟨pair,net,bal⟩⟩,square⟩

end TriangleFree.Graph
