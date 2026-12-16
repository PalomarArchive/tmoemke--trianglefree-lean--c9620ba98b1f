-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HeightOrder
public import TriangleFree.BatchLower

@[expose] public section

/-!
A row's height counts its own fee and the fees of its strict ancestors.
Containment is read on the original tests. A row still represented by
a live group cannot have a strict ancestor on the current frontier.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual HeightOrder
open scoped Classical
noncomputable section

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {g : Finset (Port n m)} {a b : Row n m}
    {T : X.L.Round k} {r : Port n m} {L : List (Row n m)}

def ancestors (H : Family n m) (a : Row n m) :=
  H.filter fun b => a = b ∨ Below a b

def rowHeight (X : Position W D K) (a : Row n m) :=
  ∑ b ∈ ancestors X.H a, X.payment.fee b

theorem mem_ancestors {H : Family n m} : b ∈ ancestors H a ↔ b ∈ H ∧ (a = b ∨ Below a b) :=
  Finset.mem_filter

theorem fee_le_height (ha : a ∈ X.H) : X.payment.fee a ≤ X.rowHeight a :=
  Finset.single_le_sum (s := ancestors X.H a)
    (fun b hb => X.payment.nonneg b (mem_ancestors.mp hb).1)
    (mem_ancestors.mpr ⟨ha, .inl rfl⟩)

theorem rowHeight_nonneg (X : Position W D K) (a : Row n m) : 0 ≤ X.rowHeight a :=
  Finset.sum_nonneg fun b hb => X.payment.nonneg b (mem_ancestors.mp hb).1

theorem not_below_live (hg : g ∈ X.L.groups) (hb : b ∈ X.H) :
    ¬ Below (g.image X.B.frame.lab) b := by
  rintro ⟨x,hx,y,hy,gate,⟨i,hi⟩,proper⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  have lab := X.B.frame.mem p (X.L.live_mark hg hp)
  rcases X.B.frame.hist.valid.2.old _ hb _ hy _ lab gate.symm with sub | dj
  · exact proper.2 sub
  exact Finset.disjoint_left.mp dj (proper.1 hi) hi

theorem rowHeight_live (hg : g ∈ X.L.groups) :
    X.rowHeight (g.image X.B.frame.lab) = X.payment.fee (g.image X.B.frame.lab) := by
  have eq : ancestors X.H (g.image X.B.frame.lab) = {g.image X.B.frame.lab} := by
    ext b
    rw [mem_ancestors, Finset.mem_singleton]
    exact ⟨fun h => (h.2.resolve_right (not_below_live hg h.1)).symm,
      by rintro rfl; exact ⟨X.B.frame.old _ hg, .inl rfl⟩⟩
  rw [rowHeight, eq, Finset.sum_singleton]

theorem rowHeight_price (hg : g ∈ X.L.groups) {p : Port n m} (hp : p ∈ g) :
    X.rowHeight (g.image X.B.frame.lab) = X.p p :=
  (rowHeight_live hg).trans (X.payment.live _ hg _ hp)

/-- Frozen rows have positive fees. There may be one vanishing initial
price, for instance immediately after a new group has been inserted. -/
structure HeightStart (X : Position W D K) : Prop where
  hidden : ∀ a ∈ X.H, (∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a) → 0 < X.payment.fee a
  unique : ∀ a ∈ X.H, ∀ b ∈ X.H, X.payment.fee a ≤ 0 → X.payment.fee b ≤ 0 → a = b

theorem FundedRows.heightStart (h : X.FundedRows) : X.HeightStart :=
  ⟨fun a ha _ => h a ha, fun a ha _ _ neg _ => False.elim ((h a ha).not_ge neg)⟩

theorem HeightStart.zero_iff (h : X.HeightStart) {q A c}
    (act : Active X.L X.S X.G q A c) (ha : a ∈ X.H) :
    (X.refresh act).rowHeight a = 0 ↔ (X.refresh act).payment.fee a = 0 := by
  by_cases live : ∃ g ∈ X.L.groups, g.image X.B.frame.lab = a
  · obtain ⟨g,hg,rfl⟩ := live
    change (X.refresh act).rowHeight (g.image (X.refresh act).B.frame.lab) = 0 ↔ _
    rw [rowHeight_live (X := X.refresh act) hg]
    rfl
  have off : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a := fun g hg e => live ⟨_,hg,e⟩
  have pos : 0 < (X.refresh act).payment.fee a :=
    (h.hidden a ha off).trans_eq ((X.payment.fixed _ ha off).trans
      ((X.refresh act).payment.fixed _ ha off).symm)
  exact iff_of_false (pos.trans_le (fee_le_height (X := X.refresh act) ha)).ne' pos.ne'

theorem HeightStart.funded (h : X.HeightStart) {q A c} (act : Active X.L X.S X.G q A c)
    (pos : (X.refresh act).Positive) : (X.refresh act).FundedRows := by
  intro a ha
  by_cases live : ∃ g ∈ X.L.groups, g.image X.B.frame.lab = a
  · obtain ⟨g,hg,rfl⟩ := live
    obtain ⟨p,hp⟩ := X.L.present _ hg
    exact (pos p ⟨_,hg,hp⟩).trans_eq ((X.refresh act).payment.live g hg p hp).symm
  have off : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a := fun g hg e => live ⟨_,hg,e⟩
  exact (h.hidden a ha off).trans_eq ((X.payment.fixed _ ha off).trans
    ((X.refresh act).payment.fixed _ ha off).symm)

namespace Step

theorem heightStart (step : X.Step T Y r) (h : X.FundedRows) : Y.HeightStart := by
  have fresh : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by
    rw [step.labels]
    rfl
  have z (a) (ha : a ∈ Y.H) (neg : Y.payment.fee a ≤ 0) : a = T.newRow X.B X.A X.c := by
    rw [step.row] at ha
    exact (Finset.mem_insert.mp ha).resolve_right fun old =>
      (h a old).not_ge ((step.fees a old).symm.trans_le neg)
  refine ⟨?_, fun a ha b hb ea eb => (z a ha ea).trans (z b hb eb).symm⟩
  intro a ha off
  exact lt_of_not_ge fun neg => off _ step.fresh_group (fresh.trans (z _ ha neg).symm)

theorem height_new (step : X.Step T Y r) : Y.rowHeight (T.newRow X.B X.A X.c) = 0 := by
  have fresh : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by
    rw [step.labels]
    rfl
  rw [← fresh, rowHeight_price step.fresh_group step.root, step.prices.fresh _ step.root]

theorem height_old (step : X.Step T Y r) (a : Row n m) : Y.rowHeight a = X.rowHeight a := by
  have fee : Y.payment.fee (T.newRow X.B X.A X.c) = 0 := by
    have old := step.height_new
    have fresh : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by
      rw [step.labels]
      rfl
    rwa [← fresh, rowHeight_live step.fresh_group, fresh] at old
  unfold rowHeight ancestors
  conv_lhs => arg 1; rw [step.row, Finset.filter_insert]
  split
  · rw [Finset.sum_insert (fun h => step.new (Finset.mem_filter.mp h).1), fee, zero_add]
    exact Finset.sum_congr rfl fun b hb => step.fees b (Finset.mem_filter.mp hb).1
  exact Finset.sum_congr rfl fun b hb => step.fees b (Finset.mem_filter.mp hb).1

theorem height_append (step : X.Step T Y r) (sorted : Desc X.rowHeight L) :
    Desc Y.rowHeight (L ++ [T.newRow X.B X.A X.c]) := by
  refine List.pairwise_append.mpr ⟨?_, by simp, ?_⟩
  · exact (show L.Pairwise _ from sorted).imp fun {a b} h => by
      rw [step.height_old, step.height_old]
      exact h
  intro a _ b hb
  obtain rfl := List.mem_singleton.mp hb
  rw [step.height_new]
  exact Y.rowHeight_nonneg _

end Step
end
end TriangleFree.Search.Position
