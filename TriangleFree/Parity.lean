-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ParityPeaks
public import TriangleFree.Exchange

@[expose] public section

/-! The two-maximizer property of a table after projection to parity.
The price of the new parity bit is constant within each of the two sides. -/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}
    {i j : Fin m} {X Y : Word m}
namespace Parity

def outsidePrice (i j : Fin m) (p : Prices 𝕂 m) : Prices 𝕂 m :=
  fun k => if k = i ∨ k = j then 0 else p k

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem price_split (i j : Fin m) (p : Prices 𝕂 m) (X : Word m) :
    pay p (parWord i j X) =
      pay (outsidePrice i j p) X + p i * asScalar (side i j X) := by
  have term (k : Fin m) : p k * asScalar (parWord i j X k) =
      outsidePrice i j p k * asScalar (X k) + if k = i then p i * asScalar (side i j X) else 0 := by
    by_cases h : k = i
    · subst k
      simp [parWord, outsidePrice, side]
    by_cases hj : k = j
    · subst k
      simp [parWord, outsidePrice, h, asScalar]
    simp [parWord, outsidePrice, h, hj]
  unfold pay
  simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem priced_bound (p : Prices 𝕂 m) (hx : X ∈ S) :
    adjust F (outsidePrice i j p) X + p i * asScalar (side i j X) ≤
      adjust (parValue i j S F) p (parWord i j X) := by
  unfold adjust
  rw [price_split, ← add_assoc]
  exact add_le_add_left (add_le_add_left (le_parValue F hx) _) _

theorem lift_max (p : Prices 𝕂 m) {U : Word m}
    (hu : MaxWord (parDomain i j S) (adjust (parValue i j S F) p) U) :
    ∃ X, parWord i j X = U ∧ Peak i j S (adjust F (outsidePrice i j p)) X ∧
      ∀ Z, Peak i j S (adjust F (outsidePrice i j p)) Z → side i j Z = side i j X →
        MaxWord (parDomain i j S) (adjust (parValue i j S F) p) (parWord i j Z) := by
  obtain ⟨X, hx, rfl, eq⟩ := parValue_attained F hu.1
  have score : adjust (parValue i j S F) p (parWord i j X) =
      adjust F (outsidePrice i j p) X + p i * asScalar (side i j X) := by
    unfold adjust
    rw [price_split, eq, add_assoc]
  refine ⟨X, rfl, ⟨hx, ?_⟩, ?_⟩
  · intro Y hy hs
    have le := (priced_bound (i := i) (j := j) (F := F) p hy).trans
      (hu.2 _ (Finset.mem_image.mpr ⟨Y,hy,rfl⟩))
    rw [hs, score] at le
    exact le_of_add_le_add_right le
  intro Z hz hs
  refine ⟨Finset.mem_image.mpr ⟨Z,hz.1,rfl⟩, fun V hv => ?_⟩
  apply (hu.2 V hv).trans
  rw [score, ← hs]
  apply le_trans _ (priced_bound p hz.1)
  exact add_le_add_left (hz.2 X hx hs.symm) _

end Parity
open Parity

/-- Among all projected words, whenever precisely two maximize after
an arbitrary change of prices, they differ in exactly two positions. -/
theorem twoMax_parValue (hij : i ≠ j) (h : Exchange S F) :
    TwoMax (parDomain i j S) (parValue i j S F) := by
  intro p U V ne hu hv only
  obtain ⟨X, rfl, hx, peak⟩ := lift_max p hu
  obtain ⟨Y, rfl, hy, _⟩ := lift_max p hv
  exact two_peaks hij (exchange_adjust h _) hx hy ne
    (fun Z hz hs => only _ (peak Z hz hs))

/-- Projecting two bits to their parity and maximizing over the hidden
bits preserves the valuated exchange property. -/
theorem exchange_parValue (hij : i ≠ j) (h : Exchange S F) :
    Exchange (parDomain i j S) (parValue i j S F) :=
  exchange_of_twoMax (twoMax_parValue hij h)

end TriangleFree
