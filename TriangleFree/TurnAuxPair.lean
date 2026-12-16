-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAuxWire

@[expose] public section

/-! Pairing for a complete network reduces to the original open panel.
Both ends of every auxiliary wire and all unused positions are included. -/
namespace TriangleFree.Graph
open Wiring Wiring.Panel Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {x y z : Transcript n m}
    {U V : Finset (Fin n)}
variable {G} (D : Panel n)
open Wiring.Panel.Routing

namespace TurnRule
variable (R : G.TurnRule M)
    (source : D.Pin → D.I) (send : D.I → D.I → Transcript n m → ℚ)
    (firstSignal firstIncidence : Transcript n m → D.Pin → ℚ)
    {w : Vec m} (L : D.Layout G w)

structure OpenPair (M : Word m) : Prop where
  internal : ∀ p : D.Pin, D.outlet p = none → ∀ z, G.Admissible M z → ∀ x y,
    G.Completed M (L.B (source p)) (L.C (source p)) x z →
    G.Completed M (L.B (source (D.mate p))) (L.C (source (D.mate p))) y z →
    firstSignal y (D.mate p) = -firstSignal x p
  external : ∀ (p : D.Pin) (v : Fin n), D.outlet p = some v → ∀ z, G.Admissible M z → ∀ x y,
    G.Completed M (L.B (source p)) (L.C (source p)) x z →
    G.Completed M ∅ {v} y z → firstIncidence y p = -firstSignal x p

theorem extended_wires (pairs : OpenPair D source firstSignal firstIncidence L M) :
    ∀ p, Wire D (R.extendRouting D source send firstSignal firstIncidence) L M p := by
  let Q := D.doubled G
  let P := R.extendRouting D source send firstSignal firstIncidence
  have original (p : Q.Pin) : Wire D P L M (Q.originalPin p) := by
    rcases p with ⟨i|i,j⟩
    · let q : D.Pin := ⟨i,j⟩
      cases h : D.outlet q with
      | none => exact R.first_internal D source send firstSignal firstIncidence L q h (pairs.internal q h)
      | some v => exact R.first_external D source send firstSignal firstIncidence L q v h (pairs.external q v h)
    exact R.auxiliary_wire D source send firstSignal firstIncidence L ⟨i,j⟩
  rintro ⟨i|v,j⟩
  · exact original ⟨i,j⟩
  change Fin (Fintype.card Q.Pin) at j
  change Wire D P L M (Q.sitePin v j)
  by_cases live : Q.acceptsPin v j
  · apply Wire.reverse
    change Wire D P L M (Q.closeMate (Q.sitePin v j))
    rw [closeMate_site,ite_eq_left live]
    exact original _
  intro z _ x y _ _
  have zero (s) : P.signal s (Q.sitePin v j) = 0 := by
    change (if Q.acceptsPin v j then R.outerSignal D firstIncidence s (Q.pinNumber.symm j)
      else 0) = 0
    exact ite_eq_right live
  change P.signal y (Q.closeMate (Q.sitePin v j)) = -P.signal x (Q.sitePin v j)
  rw [closeMate_site,ite_eq_right live,zero,zero,neg_zero]

theorem extended_compatible (pairs : OpenPair D source firstSignal firstIncidence L M)
    (reverse : ∀ z, G.Admissible M z → ∀ i j x y,
      G.Completed M (L.B i) (L.C i) x z → G.Completed M (L.B j) (L.C j) y z →
      send i j x = -send j i y) :
    (R.extendRouting D source send firstSignal firstIncidence).Compatible L M :=
  ⟨fun z ok p => R.extended_wires D source send firstSignal firstIncidence L pairs p z ok,reverse⟩

end TurnRule
end TriangleFree.Graph
