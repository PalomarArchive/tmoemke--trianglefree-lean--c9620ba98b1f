-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenTriangles
public import BitMatch.ScreenVerts
public import BitMatch.ScreenBaseSpec
public import TriangleFree.InspectTriangles

@[expose] public section

namespace BitMatch.Scan
open TriangleFree Graph Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

@[simp] theorem overlap_spec (A B : Finset (Fin n)) :
    overlap (verts A,verts B) = (A ∩ B).card := by
  simp only [overlap, filter_verts, size_verts, decide_eq_true_eq, mem_verts]
  congr 1

@[simp] theorem colour_spec (b : Bool) (x y : Fin n) :
    colour (raw G M s,b,x.val,y.val) = G.paint (if b then scanN s else M) x y := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp only [colour,raw_m,any_range,raw_edges,raw_word,readN_spec,
    Bool.false_eq_true,ite_true,ite_false,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,Fin.val_inj,paint, Prod.ext_iff]

@[simp] theorem adj_spec (x y : Fin n) :
    adj (raw G M s,x.val,y.val) = G.checkAdj M (scanN s) x y := by
  simp [adj,checkAdj]

@[simp] theorem isTri_spec (x y z : Fin n) :
    isTri (raw G M s,x.val,y.val,z.val) = true ↔
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.checkAdj M (scanN s) x y = true ∧
        G.checkAdj M (scanN s) x z = true ∧ G.checkAdj M (scanN s) y z = true := by
  simp [isTri,Fin.val_inj]

@[simp] theorem triList_spec (x y z : Fin n) :
    triList (n,x.val,y.val,z.val) = verts {x,y,z} := by
  rw [triList, verts_range]
  congr 1
  ext
  simp [Fin.val_inj]

theorem mem_triangles (l : List ℕ) :
    l ∈ triangles (raw G M s) ↔ ∃ A ∈ G.checkTriangles M (scanN s), verts A = l := by
  simp only [triangles,List.mem_dedup,triCandidates,raw_n,List.mem_flatMap,List.mem_map,List.mem_filter,
    and_assoc,exists_range,isTri_spec,triList_spec,checkTriangles,mem_image,mem_filter,
    mem_univ,true_and,Prod.exists]
  constructor
  · rintro ⟨x,y,z,a,b,c,d,e,f,h⟩
    exact ⟨{x,y,z},⟨x,y,z,a,b,c,d,e,f,rfl⟩,h⟩
  rintro ⟨_,⟨x,y,z,a,b,c,d,e,f,rfl⟩,h⟩
  exact ⟨x,y,z,a,b,c,d,e,f,h⟩

@[simp] theorem all_triangles (f : List ℕ → Bool) :
    (triangles (raw G M s)).all f = true ↔
      ∀ A ∈ G.checkTriangles M (scanN s), f (verts A) = true := by
  simp only [List.all_eq_true,mem_triangles]
  constructor
  · exact fun h A ha => h _ ⟨A,ha,rfl⟩
  · rintro h _ ⟨A,ha,rfl⟩
    exact h A ha

end BitMatch.Scan
