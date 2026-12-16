-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertProjection
public import TriangleFree.CertReferences
public import TriangleFree.CertBonus
public import TriangleFree.ReorderChange

@[expose] public section

/-!
Project the terminal paid table to an earlier cut. The future terms
depend only on the image word, so the original maximizing lifts at
the cut still attain every fiber. A price adjustment vanishing on
the two selected marks cannot make a forbidden flip neutral.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual TriangleFree.Dual.Reorder

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {Z : Position W D K} {q : Port n m → ℝ}
    {v : Fin n} {J : List (ParitySite m × ℝ)}

theorem accepts_of_position (X : Cut W D K) (Z : Position W D K) : ∃ U, accepts X.S U := by
  obtain ⟨U,top,_⟩ := Z.lift
  refine ⟨X.B.project U,fun w => ?_⟩
  rw [X.B.dom]
  exact Finset.mem_image_of_mem _ (top w).1

theorem suffix_fiber (paid : ∀ U, Z.paid v U = priced K X.H X.B.π X.B.fee v U +
    priceScore q v (X.B.f v U) + total J (X.B.f v U)) :
    FiberMax (D v) (Z.paid v) (X.B.f v)
      (withFees (shift X.G q v) (columns J) (offsets J) (charges J)) := by
  have eq (U : Word m) :
      withFees (shift X.G q v) (columns J) (offsets J) (charges J) U =
        X.G v U + priceScore q v U + total J U :=
    congrArg (_ + ·) (bonus_eq J U)
  constructor
  · intro U hU
    rw [eq,paid U]
    exact add_le_add_left (add_le_add_left ((X.B.fiber v).bound _ hU) _) _
  intro A hA
  obtain ⟨U,hU,rfl,best⟩ := (X.B.fiber v).attained A hA
  exact ⟨U,hU,rfl,by rw [eq,paid,best]⟩

theorem no_flip_at_prices (reg : Y.L.FreeRegular Y.S Y.G Y.L.groups)
    (Z : Position W D K) {i j : Fin m}
    (hi : Y.L.marked (v,i)) (hj : Y.L.marked (v,j))
    (zi : q (v,i) = 0) (zj : q (v,j) = 0)
    (A : Word m) (hA : A ∈ Y.S v) (hB : flip A i j ∈ Y.S v) :
    shift Y.G q v (flip A i j) ≠ shift Y.G q v A := by
  have fixed : priceScore q v (flip A i j) = priceScore q v A := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k = i ∨ k = j
    · rcases h with rfl | rfl
      · rw [zi,zero_mul,zero_mul]
      rw [zj,zero_mul,zero_mul]
    rw [flip,ite_eq_right h]
  obtain ⟨U,ok⟩ := Y.accepts_of_position Z
  obtain ⟨g,hg,ig⟩ := hi
  obtain ⟨h,hh,jh⟩ := hj
  intro tie
  rw [shift,shift,fixed] at tie
  exact reg.no_flip ok ⟨g,hg,hg,ig⟩ ⟨h,hh,hh,jh⟩ A hA hB (add_right_cancel tie)

end TriangleFree.Search.Cut
