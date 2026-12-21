-- SPDX-License-Identifier: Apache-2.0
module

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

/-!
A uniform machine for unframed bit strings can return all work tapes
to blank and rewind its heads. The common polynomial bounds time and
work space, including the cost of restoring the tapes.
-/
namespace RationalLP
open Turing.MultiTapeTM Cslib Cslib.Encoding

def TidyPolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c d : ℕ, ComputableTidilyInTimeAndSpaceOfLength f encBits encBits
    (fun n => c * (n + 1) ^ d) (fun n => c * (n + 1) ^ d)

theorem tidy {f : List Bool → List Bool} (h : ComputableInPolyTime f encBits encBits) :
    TidyPolyTime f := by
  obtain ⟨t,s,ht,hs,hm⟩ := h.exists_bounds
  obtain ⟨b,k,State,hfin,tm,hr⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hm
  have time := (((PolynomiallyBounded.const 2).mul ht).add
    ((PolynomiallyBounded.const 3).mul hs)).add (PolynomiallyBounded.const b)
  have space := (PolynomiallyBounded.const b).mul (hs.add (PolynomiallyBounded.const 1))
  obtain ⟨c,d,hbound⟩ := polynomiallyBounded_iff_le.mp (time.add space)
  refine ⟨c,d,k,State,hfin,tm,hr.mono ?_ ?_⟩
  · exact fun x => (Nat.le_add_right _ _).trans (hbound x.length)
  · exact fun x => (Nat.le_add_left _ _).trans (hbound x.length)

end RationalLP
