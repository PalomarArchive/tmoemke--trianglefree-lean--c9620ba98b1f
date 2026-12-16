-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertEquivalent

@[expose] public section

/-!
At a push one may replace the resulting static cut by an equivalent
one with the same prices. The displayed bits of that cut are arbitrary.
If its prices differ, take them first from the original step, then
change them by a light refresh.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {T : X.L.Round k} {r : Port n m}

theorem Equivalent.bare (e : X.Equivalent Y) (h : X.Bare) : Y.Bare := by
  refine ⟨e.rows.symm.trans h.empty,by rw [← e.layout,h.groups],?_,by rw [← e.layout,h.wire]⟩
  intro A
  have proj : Y.B.project A = X.B.project A :=
    funext fun v => (congrFun (congrFun e.sites v) (A v)).symm
  exact proj.trans (h.identity _)

theorem Step.replace (step : X.Step T Y r) (e : Y.Equivalent Z) (price : Y.p = Z.p) :
    X.Step T Z r := by
  refine ⟨step.pos,by rw [← price]; exact step.allowed,
    e.layout.symm.trans step.layout,e.sites.symm.trans step.sites,e.labels.symm.trans step.labels,
    e.domain.symm.trans step.domain,fun v U hu => ?_,by rw [← price]; exact step.prices,
    e.rows.symm.trans step.row,step.new,fun a ha => ?_,fun v U => ?_,
    by rw [← e.layout]; exact step.smaller,step.root,step.test⟩
  · have old : U ∈ Y.S v := by rw [e.domain]; exact hu
    rw [← price]
    exact (e.score v U old).symm.trans (step.stored v U old)
  · have old : a ∈ Y.H := by rw [step.row]; exact Finset.mem_insert_of_mem ha
    exact (e.payment price _ old).symm.trans (step.fees _ ha)
  rw [← price]
  exact (e.raw v U).symm.trans (step.raw v U)

theorem Step.retarget (step : X.Step T Y r) (e : Y.Equivalent Z) :
    ∃ act : Light Z.L Z.S Z.G Y.p Y.A Y.c, X.Step T (Z.refresh act) r := by
  have act : Light Z.L Z.S Z.G Y.p Y.A Y.c := ⟨e.layout ▸ Y.now.funds⟩
  exact ⟨act,step.replace (e.refresh_right act) rfl⟩

end TriangleFree.Search.Cut
