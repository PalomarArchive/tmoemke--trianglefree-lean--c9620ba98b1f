-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenReach
public import BitMatch.ScreenTrianglesSpec
public import TriangleFree.InspectReach
public import TriangleFree.SurveyNet

@[expose] public section

namespace BitMatch.Scan
open TriangleFree Graph Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))
  (A : Finset (Fin n))

theorem mem_reach (k : ℕ) (l : List ℕ) :
    l ∈ reach k (triangles (raw G M s),verts A) ↔
      ∃ B ∈ G.checkReach M (scanN s) A k, verts B = l := by
  unfold checkReach
  induction k generalizing l with
  | zero =>
    simp only [reach, List.mem_filter, mem_triangles, decide_eq_true_eq, reachRounds, mem_filter]
    constructor
    · rintro ⟨⟨B,hb,rfl⟩,eq⟩
      exact ⟨B,⟨hb,(verts_inj B A).mp eq⟩,rfl⟩
    rintro ⟨B,⟨hb,rfl⟩,rfl⟩
    exact ⟨⟨B,hb,rfl⟩,rfl⟩
  | succ k ih =>
    simp only [reach, expandTable, List.mem_filter, mem_triangles, List.any_eq_true, ih, decide_eq_true_eq,
      reachRounds, mem_filter]
    constructor
    · rintro ⟨⟨B,hb,rfl⟩,_,⟨C,hc,rfl⟩,ov⟩
      rw [overlap_spec] at ov
      exact ⟨B,⟨hb,C,hc,ov⟩,rfl⟩
    rintro ⟨B,⟨hb,C,hc,ov⟩,rfl⟩
    exact ⟨⟨B,hb,rfl⟩,_,⟨C,hc,rfl⟩,by rwa [overlap_spec]⟩

theorem any_reach (k : ℕ) (f : List ℕ → Bool) :
    (reach k (triangles (raw G M s),verts A)).any f = true ↔
      ∃ B ∈ G.checkReach M (scanN s) A k, f (verts B) = true := by
  simp only [List.any_eq_true,mem_reach]
  constructor
  · rintro ⟨_,⟨B,hb,rfl⟩,h⟩
    exact ⟨B,hb,h⟩
  · rintro ⟨B,hb,h⟩
    exact ⟨_,⟨B,hb,rfl⟩,h⟩

@[simp] theorem componentList_spec :
    componentList (n,reach 38 (triangles (raw G M s),verts A)) =
      verts (G.checkComp M (scanN s) A) := by
  rw [componentList, verts_range]
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,any_reach,decide_eq_true_eq,mem_verts,checkComp,
    mem_biUnion,id]

@[simp] theorem linked_spec (x y : Fin n) :
    linked (reach 38 (triangles (raw G M s),verts A),x.val,y.val) =
      G.checkLink M (scanN s) A x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [linked,checkLink,Bool.and_eq_true,no_test,decide_eq_true_eq,Fin.val_inj,
    any_reach,mem_verts,ne_eq]

def rawGroup : GroupData :=
  (raw G M s,reach 38 (triangles (raw G M s),verts A),verts (G.checkComp M (scanN s) A))

@[simp] theorem oddDeg_spec (x : Fin n) :
    oddDeg (rawGroup G M s A,x.val) = true ↔
      G.scanDegree (G.checkLink M (scanN s) A) (G.checkComp M (scanN s) A) M
        (scanN s) x % 2 = 1 := by
  simp only [oddDeg, colourDegree, rawGroup, filter_verts, size_verts, Bool.and_eq_true,
    linked_spec, colour_spec, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq,
    scanDegree]

end BitMatch.Scan
