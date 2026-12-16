-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyProductBase

@[expose] public section

/-! An exchange in a product takes place entirely in the block
containing the specified bit. The other block contributes the same
two summands before and after the exchange. -/
namespace TriangleFree.Forest.Tag
variable {l k : ℕ}

theorem first_flip_left (X : Word (l+k)) (i j : Fin l) :
    first (flip X (Fin.castAdd k i) (Fin.castAdd k j)) = flip (first X) i j := by
  funext a
  simp [first,flip]

theorem second_flip_left (X : Word (l+k)) (i j : Fin l) :
    second (flip X (Fin.castAdd k i) (Fin.castAdd k j)) = second X := by
  funext a
  have ne (b : Fin l) : Fin.natAdd l a ≠ Fin.castAdd k b := by
    simp only [Ne,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
    omega
  simp [second,flip,ne]

theorem first_flip_right (X : Word (l+k)) (i j : Fin k) :
    first (flip X (Fin.natAdd l i) (Fin.natAdd l j)) = first X := by
  funext a
  have ne (b : Fin k) : Fin.castAdd k a ≠ Fin.natAdd l b := by
    simp only [Ne,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
    omega
  simp [first,flip,ne]

theorem second_flip_right (X : Word (l+k)) (i j : Fin k) :
    second (flip X (Fin.natAdd l i) (Fin.natAdd l j)) = flip (second X) i j := by
  funext a
  simp [second,flip]

variable {S : Finset (Word l)} {T : Finset (Word k)}
  {F : Word l → ℚ} {H : Word k → ℚ}

theorem exchange_product (ex : Exchange S F) (ey : Exchange T H) :
    Exchange (product S T) (sumScore F H) := by
  intro X hx Y hy a
  obtain ⟨xs,xt⟩ := (mem_product S T X).mp hx
  obtain ⟨ys,yt⟩ := (mem_product S T Y).mp hy
  refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) a
  · obtain ⟨j,ne,hj,hA,hC,h⟩ := ex _ xs _ ys i hi
    refine ⟨Fin.castAdd k j,by simpa using ne,hj,?_,?_,?_⟩
    · simpa only [mem_product,first_flip_left,second_flip_left] using And.intro hA xt
    · simpa only [mem_product,first_flip_left,second_flip_left] using And.intro hC yt
    simp only [sumScore,first_flip_left,second_flip_left]
    linarith
  · obtain ⟨j,ne,hj,hA,hC,h⟩ := ey _ xt _ yt i hi
    refine ⟨Fin.natAdd l j,by simpa using ne,hj,?_,?_,?_⟩
    · simpa only [mem_product,first_flip_right,second_flip_right] using And.intro xs hA
    · simpa only [mem_product,first_flip_right,second_flip_right] using And.intro ys hC
    simp only [sumScore,first_flip_right,second_flip_right]
    linarith

end TriangleFree.Forest.Tag
