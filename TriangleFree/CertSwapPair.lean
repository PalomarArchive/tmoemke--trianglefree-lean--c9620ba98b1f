-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapFee
public import TriangleFree.CertEquivalent

@[expose] public section

/-!
Calculate the two-step stored data without using any off-domain
values. An absorbed old fee is read from its frozen increment. Both
new rows still carry only live charges after the two contractions.
-/
namespace TriangleFree.Search.Cut.Step
open TriangleFree.Dual Layout.Round

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j} {r s : Port n m}
    {u : Port n m → ℝ} {B : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u B c}
    (step : X.Step T Y r) (next : (Y.refresh act).Step S Z s)
    (sep : ∀ p, T.Clear p ∨ S.Clear p)
include step next sep

omit next in
theorem two_new :
    S.newRow Y.B B c = S.fresh.image (S.renew X.B.frame.lab (directions B c)) := by
  rw [newRow,step.labels,renew_row sep]

theorem two_rows :
    Z.H = insert (S.fresh.image (S.renew X.B.frame.lab (directions B c)))
      (insert (T.newRow X.B X.A X.c) X.H) := by
  rw [next.row]
  change insert (S.newRow Y.B B c) Y.H = _
  rw [step.two_new (B := B) (c := c) sep,step.row]

theorem two_idle (stay : T.fresh ∈ S.untouched) :
    Z.B.fee (T.newRow X.B X.A X.c) = 0 ∧
    Z.B.fee (S.fresh.image (S.renew X.B.frame.lab (directions B c))) = 0 := by
  have e : T.newRow X.B X.A X.c = T.fresh.image Z.B.frame.lab := by
    rw [← Finset.image_congr (next.stable_label stay)]
    change T.newRow X.B X.A X.c = T.fresh.image Y.B.frame.lab
    rw [step.labels]
    rfl
  rw [e,← step.two_new (B := B) (c := c) sep]
  have f : S.newRow Y.B B c = S.fresh.image Z.B.frame.lab := by rw [next.labels]; rfl
  rw [f]
  exact ⟨Z.B.idle _ (next.untouched_group stay),Z.B.idle _ next.fresh_group⟩

omit sep in
theorem two_sites :
    Z.B.f = S.mapped B (T.mapped X.A X.B.f) := by
  rw [next.sites]
  change S.mapped B Y.B.f = _
  rw [step.sites]

omit sep in
theorem two_labels :
    Z.B.frame.lab = S.renew (T.renew X.B.frame.lab X.bits) (directions B c) := by
  rw [next.labels]
  change S.renew Y.B.frame.lab (directions B c) = _
  rw [step.labels]

theorem two_raw (v) (U) :
    priced K Z.H Z.B.π Z.B.fee v U =
      priced K X.H X.B.π X.B.fee v U + priceScore (X.p-Y.p) v (X.B.f v U) +
        priceScore (u-Z.p) v (X.B.f v U) := by
  rw [next.raw]
  change priced K Y.H Y.B.π Y.B.fee v U + priceScore (u-Z.p) v (Y.B.f v U) = _
  rw [step.raw,step.sites]
  exact congrArg (_ + ·) (price_disjoint sep X.A (u-Z.p) next.prices.uncharged v (X.B.f v U))

omit sep in
theorem two_hidden {a} (ha : a ∈ X.H) (hidden : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a) :
    Z.B.fee a = X.B.fee a := by
  have mem : a ∈ (Y.refresh act).H := by
    change a ∈ Y.H
    rw [step.row]
    exact Finset.mem_insert_of_mem ha
  exact (next.charge_hidden mem (step.still_hidden ha hidden)).trans (step.charge_hidden ha hidden)

end TriangleFree.Search.Cut.Step
