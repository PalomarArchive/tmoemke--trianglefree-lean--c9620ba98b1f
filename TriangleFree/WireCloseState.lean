-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCloseMate

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset
open scoped Classical
variable {n : ℕ} (P : Panel n)

def pinBit (X : P.State) (p : P.Pin) : Bool := X p.1 p.2

/-- A site reads each available position without permuting labels. -/
noncomputable def siteWord (X : P.State) (v : Fin n) : Word (Fintype.card P.Pin) :=
  fun j => if P.acceptsPin v j then P.pinBit X (P.pinNumber.symm j) else false

theorem siteWord_pin (X : P.State) (v : Fin n) (p : P.Pin) :
    P.siteWord X v (P.pinNumber p) =
      if P.outlet p = some v then P.pinBit X p else false := by
  simp only [siteWord,acceptsPin,Equiv.symm_apply_apply]

theorem siteWord_count (X : P.State) (v : Fin n) :
    (∑ j, bit (P.siteWord X v j)) = P.load X v := by
  rw [← Equiv.sum_comp P.pinNumber (fun j => bit (P.siteWord X v j))]
  simp only [P.siteWord_pin,Fintype.sum_sigma,load,outlet]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : P.loc i j = some v <;> simp [h,bit,pinBit]

theorem siteWord_valid (X : P.State) (v : Fin n) :
    P.siteWord X v ∈ twoWords (P.acceptsPin v) ↔ P.load X v = 2 := by
  rw [two_iff,P.siteWord_count,and_iff_right]
  intro j hj
  by_contra h
  simp [siteWord,h] at hj

noncomputable def closeState (X : P.State) : P.close.State :=
  fun i => Sum.rec (motive := fun i => Word (P.closeCell i).width) X (P.siteWord X) i

noncomputable def unclose (Y : P.close.State) : P.State := fun i => Y (.inl i)

theorem closeState_left (X : P.State) (i : P.I) :
    P.closeState X (.inl i) = X i := rfl

theorem closeState_right (X : P.State) (v : Fin n) :
    P.closeState X (.inr v) = P.siteWord X v := rfl

theorem unclose_left (Y : P.close.State) (i : P.I) : P.unclose Y i = Y (.inl i) := rfl

theorem unclose_closeState (X : P.State) : P.unclose (P.closeState X) = X := rfl

theorem unclose_score (Y : P.close.State) : P.close.score Y = P.score (P.unclose Y) := by
  change (∑ i : P.I ⊕ Fin n, (P.closeCell i).F (Y i)) = P.score (P.unclose Y)
  rw [Fintype.sum_sum_type]
  have z (v : Fin n) : (P.closeCell (.inr v)).F (Y (.inr v)) = 0 := by
    change value (0 : Vec (Fintype.card P.Pin)) _ = 0
    simp [value]
  simp only [z,sum_const_zero,add_zero]
  rfl

theorem close_score (X : P.State) : P.close.score (P.closeState X) = P.score X :=
  P.unclose_score (P.closeState X)

end TriangleFree.Wiring.Panel
