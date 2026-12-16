-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HeightOrderRow

@[expose] public section

/-!
Along a live segment every ancestor fee is either frozen or equal to
one of the moving port prices. Hence the row heights are affine even
though the payments are chosen separately at each cut. The positive
prefix at the endpoint can be read using the actual fees.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual HeightOrder
open scoped Classical
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {d : Port n m → ℝ} {l t : ℝ} {L : List (Row n m)}
    {ok : List (Row n m) → Prop}

def feeSlope (X : Position W D K) (d : Port n m → ℝ) (a : Row n m) : ℝ :=
  if h : ∃ p, ∃ g ∈ X.L.groups, p ∈ g ∧ g.image X.B.frame.lab = a then d h.choose else 0

def heightSlope (X : Position W D K) (d : Port n m → ℝ) (a : Row n m) : ℝ :=
  ∑ b ∈ ancestors X.H a, X.feeSlope d b

theorem fee_along (act : Active X.L X.S X.G (X.along d t) X.A X.c) (a) (ha : a ∈ X.H) :
    (X.refresh act).payment.fee a = X.payment.fee a + t * X.feeSlope d a := by
  unfold feeSlope
  split
  next h =>
    obtain ⟨g,hg,hp,rfl⟩ := h.choose_spec
    exact ((X.refresh act).payment.live g hg _ hp).trans
      (congrArg (· + t * d _) (X.payment.live g hg _ hp).symm)
  next h =>
    have off (g) (hg : g ∈ X.L.groups) : g.image X.B.frame.lab ≠ a := by
      obtain ⟨p,hp⟩ := X.L.present _ hg
      exact fun eq => h ⟨p,g,hg,hp,eq⟩
    rw [mul_zero,add_zero]
    exact ((X.refresh act).payment.fixed _ ha off).trans (X.payment.fixed _ ha off).symm

theorem height_along (act : Active X.L X.S X.G (X.along d t) X.A X.c) :
    (X.refresh act).rowHeight = fun a => X.rowHeight a + t * X.heightSlope d a := by
  funext a
  unfold rowHeight heightSlope
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b hb => fee_along act b (mem_ancestors.mp hb).1

namespace LiveSegment

theorem height_cut_at (seg : X.LiveSegment d l) (u : ℝ) (hu : 0 ≤ u) (ul : u ≤ l)
    (funds : X.HeightStart)
    (mem : ∀ a ∈ L, a ∈ X.H) (sorted : Desc X.rowHeight L) (init : ok L)
    (step : ∀ (t) (ht : 0 ≤ t) (lt : t < l),
      PositiveBlocks (X.refresh (seg.keep t ht lt.le)).rowHeight ok L) :
    ∃ U V : List (Row n m), (U ++ V).Perm L ∧
      Desc (X.refresh (seg.keep u hu ul)).rowHeight (U ++ V) ∧ ok (U ++ V) ∧
      (∀ a ∈ U, 0 < (X.refresh (seg.keep u hu ul)).payment.fee a) ∧
      (∀ a ∈ V, (X.refresh (seg.keep u hu ul)).payment.fee a = 0) := by
  let act := seg.keep u hu ul
  have unique (a) (ha : a ∈ L) (b) (hb : b ∈ L) (ea : X.rowHeight a ≤ 0)
      (eb : X.rowHeight b ≤ 0) : a = b :=
    funds.unique _ (mem _ ha) _ (mem _ hb) ((fee_le_height (mem _ ha)).trans ea)
      ((fee_le_height (mem _ hb)).trans eb)
  have pos (s) (hs : 0 < s) (sl : s < u) (a) (ha : a ∈ L) :
      0 < X.rowHeight a + s * X.heightSlope d a := by
    let mid := seg.keep s hs.le (sl.trans_le ul).le
    rw [← congrFun (height_along mid) a]
    exact (funds.funded mid (seg.interior _ hs (sl.trans_le ul)) _ (mem _ ha)).trans_le
      (fee_le_height (X := X.refresh mid) (mem _ ha))
  have nn (a) (_ha : a ∈ L) : 0 ≤ X.rowHeight a + u * X.heightSlope d a := by
    rw [← congrFun (height_along act) a]
    exact (X.refresh act).rowHeight_nonneg a
  obtain ⟨U, V, p, s, g, up, low⟩ :=
    affine_cut X.rowHeight (X.heightSlope d) hu sorted init unique pos nn
      (fun t ht lt => by rw [← height_along (seg.keep t ht (lt.trans_le ul).le)]; exact step t ht (lt.trans_le ul))
  rw [← height_along act] at s
  refine ⟨U, V, p, s, g, ?_, ?_⟩
  · intro a ha
    have old := mem a (p.mem_iff.mp (List.mem_append_left _ ha))
    refine ((X.refresh act).payment.nonneg a old).lt_of_ne fun eq => ?_
    have z := (funds.zero_iff act old).mpr eq.symm
    rw [height_along act] at z
    exact (up a ha).ne' z
  intro a ha
  have old := mem a (p.mem_iff.mp (List.mem_append_right _ ha))
  apply (funds.zero_iff act old).mp
  rw [height_along act]
  exact low a ha

theorem height_cut (seg : X.LiveSegment d l) (funds : X.HeightStart)
    (mem : ∀ a ∈ L, a ∈ X.H) (sorted : Desc X.rowHeight L) (init : ok L)
    (step : ∀ (t) (ht : 0 ≤ t) (lt : t < l),
      PositiveBlocks (X.refresh (seg.keep t ht lt.le)).rowHeight ok L) :
    ∃ U V : List (Row n m), (U ++ V).Perm L ∧
      Desc (X.refresh (seg.keep l seg.positive.le le_rfl)).rowHeight (U ++ V) ∧ ok (U ++ V) ∧
      (∀ a ∈ U, 0 < (X.refresh (seg.keep l seg.positive.le le_rfl)).payment.fee a) ∧
      (∀ a ∈ V, (X.refresh (seg.keep l seg.positive.le le_rfl)).payment.fee a = 0) :=
  seg.height_cut_at l seg.positive.le le_rfl funds mem sorted init step

end LiveSegment
end
end TriangleFree.Search.Position
