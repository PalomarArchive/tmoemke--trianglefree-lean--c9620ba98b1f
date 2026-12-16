-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverTail

@[expose] public section

/-!
While a gate retains its projection, any change of the active prices
acts by a constant on each of its older fibers. Shift the exposed
prices by exactly that change, retaining both the bound and attainment.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V : Position W D K} {T : X.L.Round k} {r : Port n m}

theorem Step.gate_fiber (step : X.Step T Y r) {v : Fin n} {q p A c}
    (act : Active V.L V.S V.G p A c) (same : V.B.f v = Y.B.f v)
    (fiber : FiberMax (D v) (V.paid v) (X.B.f v) (X.layer T Y q v)) :
    FiberMax (D v) ((V.refresh act).paid v) (X.B.f v) (X.layer T Y (q - V.p + p) v) := by
  let change (U : Word m) := priceScore (p - V.p) v (T.proj X.A v U)
  have old (B : Word m) : (V.refresh act).paid v B = V.paid v B + change (X.B.f v B) := by
    rw [paid,paid,(V.refresh act).payment.full,V.payment.full]
    change priced K V.H V.B.π V.B.fee v B + priceScore p v (V.B.f v B) = _
    rw [same,step.sites]
    simp only [Layout.Round.mapped,Function.comp_apply,change,priceScore,Pi.sub_apply,
      sub_mul,Finset.sum_sub_distrib]
    abel
  have new (U : Word m) : X.layer T Y (q - V.p + p) v U = X.layer T Y q v U + change U := by
    change shift X.G (X.p - Y.p) v U + priceScore (q - V.p + p) v (T.proj X.A v U) =
      shift X.G (X.p - Y.p) v U + priceScore q v (T.proj X.A v U) + change U
    simp only [change,priceScore,Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  constructor
  · intro B hB
    rw [old,new]
    exact add_le_add_left (fiber.bound B hB) _
  intro U hU
  obtain ⟨B,hB,rfl,eq⟩ := fiber.attained U hU
  exact ⟨B,hB,rfl,by rw [old,new,eq]⟩

end TriangleFree.Search.Position
