-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapPair
public import TriangleFree.CertSwapPrices

@[expose] public section

/-!
A diamond with the same traces and the same frozen increments has
the same terminal cut, including every frozen charge on the original
rows. No equality of the intermediate tables or assignments is used.
-/
namespace TriangleFree.Search.Cut.Step
open TriangleFree.Dual Layout.Round

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z I O : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j}
    {R : X.L.Round j} {Q : I.L.Round k} {r s : Port n m}
    {u a b : Port n m → ℝ} {B : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u B c} {in1 : Light X.L X.S X.G a B c}
    {in2 : Light I.L I.S I.G b X.A X.c}
    (step : X.Step T Y r) (next : (Y.refresh act).Step S Z s)
    (first : (X.refresh in1).Step R I s) (last : (I.refresh in2).Step Q O r)
    (sep : ∀ p, T.Clear p ∨ S.Clear p)
    (back : S.SameVisit R) (fwd : T.SameVisit Q)

include step next first last sep back fwd

theorem swap_eq (stay : T.fresh ∈ S.untouched) (keep : R.fresh ∈ Q.untouched)
    (layout : Q.next last.pos = S.next next.pos)
    (rate1 : a-I.p = u-Z.p) (rate2 : b-O.p = X.p-Y.p) :
    O.Equivalent Z := by
  have rev (p) : R.Clear p ∨ Q.Clear p :=
    (sep p).symm.imp (back.clear p).mp (fwd.clear p).mp
  have rows : O.H = Z.H := by
    rw [first.two_rows last rev,step.two_rows next sep]
    change insert (Q.fresh.image (Q.renew X.B.frame.lab X.bits))
      (insert (R.fresh.image (R.renew X.B.frame.lab (directions B c))) X.H) = _
    rw [← back.fresh,← back.renew,← fwd.fresh,← fwd.renew,Finset.insert_comm]
    rfl
  refine ⟨last.layout.trans (layout.trans next.layout.symm),rows,?_,?_,?_,?_⟩
  · rw [first.two_sites last,step.two_sites next]
    change Q.mapped X.A (R.mapped B X.B.f) = _
    rw [map_commute sep X.A B X.B.f]
    unfold Layout.Round.mapped
    rw [← back.proj,← fwd.proj]
  · rw [first.two_labels last,step.two_labels next]
    change Q.renew (R.renew X.B.frame.lab (directions B c)) X.bits = _
    rw [← fwd.renew,← back.renew,renew_commute sep]
  · intro v U
    rw [first.two_raw last rev,step.two_raw next sep]
    change priced K X.H X.B.π X.B.fee v U + priceScore (a-I.p) v (X.B.f v U) +
      priceScore (b-O.p) v (X.B.f v U) = _
    rw [rate1,rate2,add_right_comm]
  intro h hh
  obtain ⟨zeroT,zeroS⟩ := step.two_idle next sep stay
  obtain ⟨zeroR,zeroQ⟩ := first.two_idle last rev keep
  change O.B.fee (R.fresh.image (R.renew X.B.frame.lab (directions B c))) = 0 at zeroR
  change O.B.fee (Q.fresh.image (Q.renew X.B.frame.lab X.bits)) = 0 at zeroQ
  rw [← back.fresh,← back.renew] at zeroR
  rw [← fwd.fresh,← fwd.renew] at zeroQ
  rw [rows,step.two_rows next sep] at hh
  rcases Finset.mem_insert.mp hh with rfl | old
  · exact zeroR.trans zeroS.symm
  rcases Finset.mem_insert.mp old with rfl | old
  · exact zeroQ.trans zeroT.symm
  by_cases live : ∃ g ∈ X.L.groups, g.image X.B.frame.lab = h
  · obtain ⟨g,hg,rfl⟩ := live
    obtain ⟨p,hp⟩ := X.L.present _ hg
    have e : O.B.fee (g.image X.B.frame.lab) = (a-I.p) p + (b-O.p) p :=
      first.two_at last rev hg hp
    rw [e,rate1,rate2,add_comm]
    exact (step.two_at next sep hg hp).symm
  have hidden : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ h :=
    fun g hg e => live ⟨g,hg,e⟩
  exact (first.two_hidden last old hidden).trans (step.two_hidden next old hidden).symm

end TriangleFree.Search.Cut.Step
