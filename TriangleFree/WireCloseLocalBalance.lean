-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompilePlan
public import TriangleFree.WireClose

@[expose] public section

namespace TriangleFree.Wiring.Panel.Charts
open Finset Graph TriangleFree.Dual
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
  {D : P.Charts G M w} {X : P.State} {v : P.I} {x : Transcript n m}

/-- All positions read from one chart already balance pointwise. -/
theorem Consistent.balance (ok : D.Consistent) (self : ∀ i, D.reader ⟨v,i⟩ = v)
    (hx : D.Valid v x) : ∑ i, D.signal v x ⟨v,i⟩ = 0 := by
  obtain ⟨z,hz,h⟩ := hx
  have seen (i) : D.Sees (D.reader ⟨v,i⟩) x z := by rw [self]; exact h
  have split (i) : D.signal v x ⟨v,i⟩ = ∑ j, D.part v i j x := by
    simpa only [self] using ok.split z hz v i x (seen i)
  have rev (i j) : D.part v i j x = - D.part v j i x := ok.cancel z hz v i j x x (seen i) (seen j)
  have neg : (∑ i, ∑ j, D.part v i j x) = -(∑ i, ∑ j, D.part v i j x) := by
    calc
      _ = ∑ i, ∑ j, - D.part v j i x :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => rev i j
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  rw [sum_congr rfl fun i _ => split i]
  linarith only [neg]

theorem Consistent.fixed (ok : D.Consistent) (hx : D.Valid v x)
    {p : P.Pin} (designated : D.reader p = v) (off : P.mate p = p) :
    D.signal v x p = 0 := by
  obtain ⟨z,hz,h⟩ := hx
  have a : D.Sees (D.reader p) x z := by rw [designated]; exact h
  have b : D.Sees (D.reader (P.mate p)) x z := by rw [off]; exact a
  have same := ok.paired z hz p x x a b
  rw [off,designated] at same
  linarith only [same]

theorem change_abs {r : ℕ} (A : Word r) (i : Fin r) (u : Bool) {s : ℚ}
    (size : |s| = |bit u - bit (A i)|) : sign A i * |s| = bit u - bit (A i) := by
  rw [size]
  unfold sign bit
  cases A i <;> cases u <;> norm_num

end TriangleFree.Wiring.Panel.Charts
