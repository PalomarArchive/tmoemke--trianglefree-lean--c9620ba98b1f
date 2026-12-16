-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapLabel
public import TriangleFree.CertBatchKeep

@[expose] public section

/-!
Read a previously visible fee from the two frozen increments at
one of its ports. A hidden row cannot become active again.
-/
namespace TriangleFree.Search.Cut.Step
open TriangleFree.Dual

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j} {r s : Port n m}
    {u : Port n m → ℝ} {B : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u B c} {g : Finset (Port n m)} {a : Row n m}
    (step : X.Step T Y r)
include step

theorem still_hidden (ha : a ∈ X.H)
    (hidden : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a) :
    ∀ g ∈ Y.L.groups, g.image Y.B.frame.lab ≠ a := by
  intro g hg eq
  have stay := step.untouched_of_old hg (eq.symm ▸ ha)
  exact hidden _ (T.mem_untouched.mp stay).1 ((Finset.image_congr (step.stable_label stay)).trans eq)

theorem charge_hidden (ha : a ∈ X.H)
    (hidden : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a) :
    Y.B.fee a = X.B.fee a := by
  have mem : a ∈ Y.H := by rw [step.row]; exact Finset.mem_insert_of_mem ha
  rw [← Y.payment.fixed _ mem (step.still_hidden ha hidden),step.fees _ ha,X.payment.fixed _ ha hidden]

theorem buried (hg : g ∈ X.L.groups) (lost : g ∉ T.untouched) :
    ∀ h ∈ Y.L.groups, h.image Y.B.frame.lab ≠ g.image X.B.frame.lab := by
  intro h hh eq
  have stay := step.untouched_of_old hh (eq.symm ▸ X.B.frame.old _ hg)
  have e := (Finset.image_congr (step.stable_label stay)).trans eq
  exact lost (X.B.frame_inj (T.mem_untouched.mp stay).1 hg e ▸ stay)

theorem charge_at (hg : g ∈ X.L.groups) {p} (hp : p ∈ g) :
    Y.B.fee (g.image X.B.frame.lab) = (X.p - Y.p) p := by
  by_cases stay : g ∈ T.untouched
  · rw [Finset.image_congr (step.stable_label stay),Y.B.idle _ (step.untouched_group stay),
      step.prices.uncharged _ (T.clear_untouched stay hp)]
  have mem : g.image X.B.frame.lab ∈ Y.H := by
    rw [step.row]
    exact Finset.mem_insert_of_mem (X.B.frame.old _ hg)
  rw [← Y.payment.fixed _ mem (step.buried hg stay),step.fees _ (X.B.frame.old _ hg),
    X.payment.live _ hg _ hp,Pi.sub_apply,step.prices.dropped _ (T.touched_full hg stay hp),sub_zero]

theorem two_at (next : (Y.refresh act).Step S Z s) (sep : ∀ p, T.Clear p ∨ S.Clear p)
    (hg : g ∈ X.L.groups) {p} (hp : p ∈ g) :
    Z.B.fee (g.image X.B.frame.lab) = (X.p-Y.p) p + (u-Z.p) p := by
  by_cases stay : g ∈ T.untouched
  · rw [Finset.image_congr (step.stable_label stay),
      step.prices.uncharged _ (T.clear_untouched stay hp),zero_add]
    exact next.charge_at (step.untouched_group stay) hp
  have mem : g.image X.B.frame.lab ∈ (Y.refresh act).H := by
    change _ ∈ Y.H
    rw [step.row]
    exact Finset.mem_insert_of_mem (X.B.frame.old _ hg)
  have eq : (u-Z.p) p = 0 :=
    next.prices.uncharged p ((sep p).resolve_left (T.touched_full hg stay hp))
  rw [eq,add_zero,next.charge_hidden mem (step.buried hg stay)]
  exact step.charge_at hg hp

end TriangleFree.Search.Cut.Step
