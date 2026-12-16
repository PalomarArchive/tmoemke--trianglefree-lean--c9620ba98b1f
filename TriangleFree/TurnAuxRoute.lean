-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAux

@[expose] public section

/-! The auxiliary cells and their two physical ends have fixed signed
readers, independent of all choices made on the open first copy. -/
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

noncomputable def innerSignal (x : Transcript n m) : (D.doubled G).Pin → ℚ
  | ⟨.inl i,j⟩ => firstSignal x ⟨i,j⟩
  | ⟨.inr i,j⟩ => R.auxSignal x ⟨i,j⟩

noncomputable def outerSignal (x : Transcript n m) : (D.doubled G).Pin → ℚ
  | ⟨.inl i,j⟩ => firstIncidence x ⟨i,j⟩
  | ⟨.inr i,j⟩ => R.auxIncidence x ⟨i,j⟩

noncomputable def closedSignal (x : Transcript n m) : (D.complete G).Pin → ℚ
  | ⟨.inl i,j⟩ => R.innerSignal D firstSignal x ⟨i,j⟩
  | ⟨.inr v,j⟩ =>
    if (D.doubled G).acceptsPin v j then
      R.outerSignal D firstIncidence x ((D.doubled G).pinNumber.symm j)
    else 0

noncomputable def extendRouting : D.Routing G where
  source := source
  send := send
  signal := R.closedSignal D firstSignal firstIncidence

theorem signal_aux (x : Transcript n m) (p : (auxiliary G).Pin) :
    (R.extendRouting D source send firstSignal firstIncidence).signal x ⟨rest D p.1,p.2⟩ =
      R.auxSignal x p := rfl

theorem signal_site (x : Transcript n m) (v : Fin (n+n)) (p : (D.doubled G).Pin) :
    (R.extendRouting D source send firstSignal firstIncidence).signal x
      ((D.doubled G).sitePin v ((D.doubled G).pinNumber p)) =
    if (D.doubled G).outlet p = some v then R.outerSignal D firstIncidence x p else 0 := by
  let Q := D.doubled G
  change (if Q.acceptsPin v (Q.pinNumber p) then
    R.outerSignal D firstIncidence x (Q.pinNumber.symm (Q.pinNumber p)) else 0) = _
  simp only [Q,acceptsPin,Equiv.symm_apply_apply]

theorem auxiliary_balance {w : Vec m} (L : D.Layout G w) (i : (auxiliary G).I)
    (x : Transcript n m)
    (valid : ((R.extendRouting D source send firstSignal firstIncidence).charts L M).Valid
      (rest D (G := G) i) x) :
    (∑ j, (R.extendRouting D source send firstSignal firstIncidence).signal x
      ⟨rest D i,j⟩) = 0 := by
  obtain ⟨_,ok,seen⟩ := valid
  exact R.auxiliary_zero i seen ok

end TurnRule
end TriangleFree.Graph
