-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertUndoPrices

@[expose] public section

/-!
Removing a zero row preserves each surviving fee and the full bound.
This also includes older frozen rows absent from the active layout.
-/
namespace TriangleFree.Search.Cut.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {q : Port n m → ℝ} {A U : Assignment n m} {c f : Port n m → Bool}
    (act : Active Y.L Y.S Y.G q A c) (zero : q r = 0)
    (old : Active X.L X.S X.G (X.p - Y.p + q) U f)

include step act zero

/-- This identity holds for any original payment at the restored
prices. It can therefore be used to construct the active word. -/
theorem reopen_table (F : X.B.Payment (X.p - Y.p + q)) :
    priced K X.H F.π F.fee = (Y.realize act).paid := by
  funext v Z
  rw [Position.paid,F.full,(Y.realize act).payment.full]
  change priced K X.H X.B.π X.B.fee v Z + priceScore (X.p - Y.p + q) v (X.B.f v Z) =
    priced K Y.H Y.B.π Y.B.fee v Z + priceScore q v (Y.B.f v Z)
  rw [step.raw,step.sites]
  change _ = _ + priceScore q v (T.proj X.A v (X.B.f v Z))
  rw [T.price_outside X.A q (step.hidden_zero act.funds zero)]
  simp only [priceScore,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_assoc]

include old

theorem reopen_paid : (X.realize old).paid = (Y.realize act).paid :=
  step.reopen_table act zero (X.realize old).payment

theorem reopen_fees (a) (ha : a ∈ X.H) :
    (X.realize old).payment.fee a = (Y.realize act).payment.fee a := by
  have lab (g) (hg : g ∈ T.untouched) :
      g.image Y.B.frame.lab = g.image X.B.frame.lab := by
    rw [step.labels]
    exact Finset.image_congr fun _ hp => T.renew_away _ _ (T.untouched_away hg hp)
  by_cases kept : ∃ g ∈ T.untouched, g.image X.B.frame.lab = a
  · obtain ⟨g,hg,rfl⟩ := kept
    have mem := (T.mem_untouched.mp hg).1
    obtain ⟨p,hp⟩ := X.L.present g mem
    have e : (Y.realize act).payment.fee (g.image Y.B.frame.lab) = q p :=
      (Y.realize act).payment.live g (step.untouched_group hg) p hp
    rw [lab _ hg] at e
    rw [e]
    exact ((X.realize old).payment.live g mem p hp).trans
      ((step.reopen_price act.funds zero mem hp).trans (ite_eq_left hg))
  have inY : a ∈ Y.H := by rw [step.row]; exact Finset.mem_insert_of_mem ha
  have stable (g) (hg : g ∈ Y.L.groups) : g.image Y.B.frame.lab ≠ a := by
    rw [step.layout] at hg
    rcases (T.mem_next step.pos).mp hg with rfl | live
    · rw [step.labels]
      exact fun eq => step.new ((show T.newRow X.B X.A X.c = a from eq).symm ▸ ha)
    rw [lab _ live]
    exact fun eq => kept ⟨_,live,eq⟩
  have eqY : (Y.realize act).payment.fee a = Y.payment.fee a :=
    ((Y.realize act).payment.fixed a inY stable).trans (Y.payment.fixed a inY stable).symm
  rw [eqY,step.fees a ha]
  by_cases live : ∃ g ∈ X.L.groups, g.image X.B.frame.lab = a
  · obtain ⟨g,hg,e⟩ := live
    have gone : g ∉ T.untouched := fun h => kept ⟨g,h,e⟩
    obtain ⟨p,hp⟩ := X.L.present g hg
    rw [← e,X.payment.live g hg p hp]
    exact ((X.realize old).payment.live g hg p hp).trans
      ((step.reopen_price act.funds zero hg hp).trans (ite_eq_right gone))
  have inactive (g) (hg : g ∈ X.L.groups) : g.image X.B.frame.lab ≠ a :=
    fun e => live ⟨g,hg,e⟩
  exact ((X.realize old).payment.fixed a ha inactive).trans (X.payment.fixed a ha inactive).symm

theorem reopen_value : (X.realize old).value = (Y.realize act).value := by
  have scores (v) : shift X.G (X.p - Y.p + q) v (U v) = shift Y.G q v (A v) := by
    obtain ⟨B,hb,_,eb⟩ := (X.realize old).lift
    obtain ⟨C,hc,_,ec⟩ := (Y.realize act).lift
    have peak : MaxWord (D v) ((X.realize old).paid v) (B v) := hb v
    have score : (X.realize old).paid v (B v) = shift X.G (X.p - Y.p + q) v (U v) := eb v
    rw [step.reopen_paid act zero old] at peak score
    exact score.symm.trans ((le_antisymm ((hc v).2 _ peak.1)
      (peak.2 _ (hc v).1)).trans (ec v))
  have cleared : (Y.realize act).payment.fee (T.newRow X.B X.A X.c) = 0 := by
    have eq : T.newRow X.B X.A X.c = T.fresh.image Y.B.frame.lab := by rw [step.labels]; rfl
    rw [eq]
    exact ((Y.realize act).payment.live _ step.fresh_group _ step.root).trans zero
  change eval U (shift X.G (X.p - Y.p + q)) - ∑ a ∈ X.H, (X.realize old).payment.fee a =
    eval A (shift Y.G q) - ∑ a ∈ Y.H, (Y.realize act).payment.fee a
  rw [step.row,Finset.sum_insert step.new,cleared,zero_add,
    Finset.sum_congr rfl (step.reopen_fees act zero old)]
  exact congrArg (fun z => z - ∑ a ∈ X.H, (Y.realize act).payment.fee a)
    (Finset.sum_congr rfl fun v _ => scores v)

end TriangleFree.Search.Cut.Step
