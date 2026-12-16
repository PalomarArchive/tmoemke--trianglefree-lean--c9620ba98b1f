-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Roots

@[expose] public section

/-! All fresh marks are possible exits from the new center. Use the
union of their input sets to move prices together. -/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)

noncomputable def active (i : Fin B.k) : Network (Port n m) where
  mate := W.rev
  inv := W.inv
  edge := Link B.dom H B.current
  sym := Link.symm
  ok z := B.outside z ∧ aligned W B.current z
  paired z := by
    rw [aligned_mate]
    exact and_congr ⟨fun h => by simpa only [W.inv z] using B.outside_mate h,
      B.outside_mate⟩ Iff.rfl
  root := B.C.left i
  bad h := (h.1 i).1 rfl

def reached (z : Port n m) := ∃ i, (B.active H i).Input z
def crossing := ∃ x y, B.reached H x ∧ B.reached H y ∧ Link B.dom H B.current x y
def hit := ∃ i, (B.active H i).Hit

theorem active_retired (_top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (i) (p) : ¬ Link B.dom H B.current (B.C.right i) p := by
  rintro ⟨_,e⟩
  obtain ⟨X,_,eq⟩ := Finset.mem_image.mp e.2.1
  have erased : B.C.firstProj B.word B.same (B.C.right i).1 X (B.C.right i).2 = false :=
    B.C.first_project_erased B.word B.same (fun _ => X) i
  rw [eq] at erased
  have hv : B.current (B.C.right i).1 (B.C.right i).2 = false :=
    B.C.first_project_erased B.word B.same B.word i
  simp [flip,hv] at erased

end TriangleFree.Search.FirstCycle
