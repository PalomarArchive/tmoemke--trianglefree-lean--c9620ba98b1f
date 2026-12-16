-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Extract
public import TriangleFree.Branches

@[expose] public section

/-! The search from one mark of the new center. We keep the original
involution to refer to the exterior wires. Each old cycle wire has one
retired port which cannot participate in any turn. -/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

abbrev same : B.C.AtGates := fun i => (B.turns i).1
abbrev dom := B.C.firstDomain B.word B.same S
noncomputable abbrev score := B.C.firstScore B.word B.same S G
abbrev current := B.C.firstProject B.word B.same B.word
abbrev outside (z : Port n m) := ∀ j, z ≠ B.C.left j ∧ z ≠ B.C.right j

theorem single : B.C.Single B.word := by
  have pos := B.positive
  let i : Fin B.k := ⟨B.k - 1, by omega⟩
  refine ⟨i,(B.last i).mpr (by unfold i; simp; omega),?_⟩
  intro j ne
  exact not_not.mp fun h => ne (Fin.ext (by have := (B.last j).mp h; unfold i; simp; omega))

theorem valid : IsRow W (B.C.markSet B.word) := B.C.first_valid B.word B.same B.single

theorem peak (v) : MaxWord (B.dom v) (B.score v) (B.current v) :=
  (B.C.first_tight B.word B.same B.start.peak v).1

theorem exchange (v) : Exchange (B.dom v) (B.score v) :=
  B.C.first_exchange B.word B.same B.start.exchange v

theorem zero (i) : B.current (B.C.left i).1 (B.C.left i).2 = false :=
  B.C.first_mark_zero B.word B.same i

theorem retired (i) (p) : ¬ Link B.dom B.score B.current (B.C.right i) p := by
  rintro ⟨_,e⟩
  obtain ⟨X,_,eq⟩ := Finset.mem_image.mp e.2.1
  have erased : B.C.firstProj B.word B.same (B.C.right i).1 X (B.C.right i).2 = false :=
    B.C.first_project_erased B.word B.same (fun _ => X) i
  rw [eq] at erased
  have hv : B.current (B.C.right i).1 (B.C.right i).2 = false :=
    B.C.first_project_erased B.word B.same B.word i
  simp [flip,hv] at erased

theorem outside_mate {z} (h : B.outside z) : B.outside (W.rev z) := B.C.off_mate h

theorem outside_faults (z) (off : B.outside z) :
    z ∈ faults W B.current ↔ z ∈ D := by
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun E : Finset (Port n m) => z ∈ E) B.targets))
  rw [otherFaults,Finset.mem_sdiff]
  let a : Fin B.k := ⟨0,B.positive⟩
  have off' := B.outside_mate off
  have ne : z ≠ W.rev (B.C.left a) := fun e => (off' a).1
    ((congrArg W.rev e).trans (W.inv _))
  have no : z ∉ ({B.C.left a,W.rev (B.C.left a)} : Finset _) := by simp [(off a).1,ne]
  rw [and_iff_left no,mem_faults,mem_faults,current,B.C.first_project_outside _ _ _ z off,
    B.C.first_project_outside _ _ _ _ off']

noncomputable def net (i : Fin B.k) : Network (Port n m) where
  mate := W.rev
  inv := W.inv
  edge := Link B.dom B.score B.current
  sym := Link.symm
  ok z := B.outside z ∧ aligned W B.current z
  paired z := by
    rw [aligned_mate]
    exact and_congr ⟨fun h => by simpa only [W.inv z] using B.outside_mate h,
      B.outside_mate⟩ Iff.rfl
  root := B.C.left i
  bad h := (h.1 i).1 rfl

end TriangleFree.Search.FirstCycle
