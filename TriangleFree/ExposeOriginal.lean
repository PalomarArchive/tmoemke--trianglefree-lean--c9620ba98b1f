-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveUndo
public import TriangleFree.Backtrace

@[expose] public section

/-!
Recover an original paid maximizer above a prescribed maximizing
orientation of the most recent layer, including at a positive fee.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {q : Port n m → ℝ} {A B : Assignment n m} {c : Port n m → Bool}

include step

theorem layer_original (act : Active Y.L Y.S Y.G q A c)
    (peak : ∀ v, MaxWord (X.S v) (X.layer T Y q v) (B v)) :
    ∃ U : Assignment n m, (∀ v, MaxWord (D v) ((Y.refresh act).paid v) (U v)) ∧
      X.B.project U = B ∧ Y.B.project U = T.project X.A B ∧ X.Attains U := by
  have mem (v) : B v ∈ (D v).image (X.B.f v) := by
    rw [← X.B.dom]
    exact (peak v).1
  choose U hu proj raw using fun v => (X.B.fiber v).attained _ (mem v)
  have project : X.B.project U = B := funext proj
  have last : Y.B.project U = T.project X.A B := by rw [← step.projection,project]
  refine ⟨U,fun v => ⟨hu v,fun Z hz => ?_⟩,project,last,hu,fun v => by rw [project,raw]⟩
  have eq : (Y.refresh act).paid v (U v) = X.layer T Y q v (B v) := by
    rw [paid,(Y.refresh act).payment.full]
    change priced K Y.H Y.B.π Y.B.fee v (U v) + priceScore q v (Y.B.project U v) = _
    rw [step.raw,raw,proj,last]
    rfl
  rw [eq,← ((step.layer_fiber q v).tight (peak v)).2]
  exact (((Y.refresh act).payment.fiber v).bound _ hz).trans
    ((step.layer_top (peak v)).2 _ (by rw [Y.B.dom]; exact Finset.mem_image_of_mem _ hz))

end TriangleFree.Search.Position.Step
