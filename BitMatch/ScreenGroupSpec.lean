-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenGroup
public import BitMatch.ScreenReachSpec
public import BitMatch.ScreenSignSpec
public import TriangleFree.SurveyScreen

@[expose] public section

namespace BitMatch.Scan
open TriangleFree Graph Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))
  (A : Finset (Fin n))

set_option synthInstance.maxSize 1024

@[simp] theorem sum_reports (f : Report → ℤ) :
    ((cellCode s).map f).sum = ∑ p ∈ s, f (rep p) := by
  let t := (Query.Table.fin n).prod (Graph.starTable m)
  have he : (t.entries.filter fun p => decide (p ∈ s)).toFinset = s := by
    ext p
    simp [t.covers]
  rw [cellCode,List.map_map,← List.sum_toFinset _ (t.nodup.filter _),he]
  rfl

@[simp] theorem reportSum_spec (p : Fin n × Star m) :
    reportSum (rawGroup G M s A,rep p) =
      G.scanNet (G.checkLink M (scanN s) A) M p.1 p.2 := by
  simp only [reportSum,rawGroup,raw_m,sum_range,raw_edges,linked_spec,scanNet,
    Finset.sum_filter,Fin.sum_univ_add]
  simp only [scanBlock,linkAt,mem_filter,mem_univ,true_and,Fin.append_left,Fin.append_right,
    Bool.not_false,Bool.true_and,Bool.false_eq_true,ite_false,sum_const_zero,add_zero]
  simp only [sign_ordinary]

@[simp] theorem vertexSum_spec (x : Fin n) :
    vertexSum (rawGroup G M s A,x.val) =
      sumAt s (G.scanNet (G.checkLink M (scanN s) A) M) x := by
  have ht : (rawGroup G M s A).1.2.2.2 = cellCode s := rfl
  simp only [vertexSum,ht,sum_reports,reportSum_spec,sumAt,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  simp only [rep,Fin.val_inj,decide_eq_true_eq]
  split <;> simp_all

@[simp] theorem balance_spec (b : Bool) (z : ℤ) :
    balance (b,z) = true ↔ (b = true → z = 1 ∨ z = -1) ∧ (¬b = true → z = 0) := by
  cases b <;> simp [balance]

@[simp] theorem groupOK_spec :
    groupOK (rawGroup G M s A) =
      (decide ((G.checkComp M (scanN s) A).card ≤ 13) &&
      G.checkGroup s (G.checkLink M (scanN s) A) (G.checkComp M (scanN s) A) M (scanN s)) := by
  apply Bool.eq_iff_iff.mpr
  have hr : (rawGroup G M s A).1 = raw G M s := rfl
  have hc : (rawGroup G M s A).2.2 = verts (G.checkComp M (scanN s) A) := rfl
  simp only [groupOK,hr,hc,size_verts,all_verts,queried_spec,← Finset.subset_iff,checkGroup]
  split
  · simp only [Bool.and_eq_true,decide_eq_true_eq,filter_verts,size_verts,oddDeg_spec,
      all_verts,balance_spec,vertexSum_spec,sum_verts,ne_eq]
  · rfl

@[simp] theorem groups_spec : groups (raw G M s) = G.checkGroups M s := by
  apply Bool.eq_iff_iff.mpr
  simp only [groups, scanGroups, all_triangles, seedOK, raw_n, componentList_spec, checkGroups, scanAll_iff,
    seedData_eq]
  exact forall_congr' fun A => forall_congr' fun _ =>
    iff_of_eq (congrArg (· = true) (groupOK_spec G M s A))

end BitMatch.Scan
