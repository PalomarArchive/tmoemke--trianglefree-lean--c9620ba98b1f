-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBatchLower
public import TriangleFree.HeightOrderRow

@[expose] public section

/-!
The presence of a strict ancestor precludes a live representative.
Thus even arbitrary changes of funded prices on the rest of a
certified stack leave an absorbed fee unchanged.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open Position (GateKey Below)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {π : Fin n → Finset (GateKey m)}
    {T : X.L.Round k} {r : Port n m} {g : Finset (Port n m)} {c p : Row n m}

theorem not_below_live (hg : g ∈ X.L.groups) (hp : p ∈ X.H) :
    ¬ Below (g.image X.B.frame.lab) p := by
  rintro ⟨x,hx,y,hy,gate,⟨i,hi⟩,proper⟩
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  have lab := X.B.frame.mem a (X.L.live_mark hg ha)
  rcases X.B.frame.hist.valid.2.old _ hp _ hy _ lab gate.symm with sub | dj
  · exact proper.2 sub
  exact Finset.disjoint_left.mp dj (proper.1 hi) hi

theorem GateStack.frozen_fee (path : X.GateStack π Y) (hc : c ∈ X.H) (hp : p ∈ X.H)
    (below : Below c p) : Y.payment.fee c = X.payment.fee c := by
  induction path with
  | start => rfl
  | @move q A f U prev act ih =>
    have off : ∀ g ∈ U.L.groups, g.image U.B.frame.lab ≠ c := by
      intro g hg eq
      exact not_below_live hg (prev.subset hp) (eq.symm ▸ below)
    exact ((U.refresh act).payment.fixed c (prev.subset hc) off).trans
      ((U.payment.fixed c (prev.subset hc) off).symm.trans ih)
  | push prev step _ ih => exact (step.fees c (prev.subset hc)).trans ih

theorem Step.fee_absorbed (step : X.Step T Y r) (tail : Y.GateStack π Z)
    (hg : g ∈ X.L.groups) (gone : g ∉ T.untouched) {a : Port n m} (ha : a ∈ g) :
    Z.payment.fee (g.image X.B.frame.lab) = X.p a := by
  have old := X.B.frame.old g hg
  have mem : g.image X.B.frame.lab ∈ Y.H := by
    rw [step.row]
    exact Finset.mem_insert_of_mem old
  have new : T.newRow X.B X.A X.c ∈ Y.H := by
    rw [step.row]
    exact Finset.mem_insert_self _ _
  exact (tail.frozen_fee mem new (step.below hg gone)).trans
    ((step.fees _ old).trans (X.payment.live g hg a ha))

end TriangleFree.Search.Cut
