-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverRevisit

@[expose] public section

/-!
A blocked word is new even after projecting out the failing layer.
Otherwise both orientations from a positive price in the earlier
history would transport to the terminal prices. Exchange at the
earlier gate forces two further coordinates of disagreement.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z U V : Position W D K} {v : Fin n} {q : Port n m → ℝ}
    {T : X.L.Round j} {r : Port n m} {B C : Word m} {s : ParitySite m}

/-- The entire spread of scores in a projected fiber is frozen. -/
theorem Stack.gate_difference (st : U.Stack Z i) (eq : U.B.f v B = U.B.f v C) :
    Z.B.f v B = Z.B.f v C ∧ Z.paid v B - Z.paid v C = U.paid v B - U.paid v C := by
  induction st with
  | start => exact ⟨eq,rfl⟩
  | @move i p A c Y _ act ih =>
    refine ⟨ih.1,Eq.trans ?_ ih.2⟩
    rw [paid,paid,(Y.refresh act).payment.full,(Y.refresh act).payment.full,
      Y.payment.full,Y.payment.full]
    change priced K Y.H Y.B.π Y.B.fee v B + priceScore p v (Y.B.f v B) -
      (priced K Y.H Y.B.π Y.B.fee v C + priceScore p v (Y.B.f v C)) = _
    rw [ih.1]
    abel
  | push _ step ih =>
    rw [step.same_score,step.sites]
    simp only [Layout.Round.mapped,Function.comp_apply,ih.1,ih.2,and_self]

theorem GateLayer.excludes (lay : X.GateLayer T Y U v q) (step : X.Step T Y r)
    (st : U.Stack Z i) (top : MaxWord (D v) (Z.paid v) B) (hs : s ∈ T.sites X.A v)
    (off : Y.B.f v B s.i = false)
    (bad : ∀ B', MaxWord (D v) (Z.paid v) B' → X.B.f v B' ≠ flip (X.B.f v B) s.i s.j)
    (old : MaxWord (D v) (U.paid v) C) : Y.B.f v B ≠ Y.B.f v C := by
  intro eq
  have spread := (st.gate_difference (show U.B.f v B = U.B.f v C from by rw [lay.same,eq])).2
  have best : MaxWord (D v) (U.paid v) B :=
    ⟨top.1,fun A hA => (old.2 A hA).trans (sub_nonneg.mp
      (spread ▸ sub_nonneg.mpr (top.2 C old.1)))⟩
  obtain ⟨B',best',ef⟩ := lay.flip_at step hs best off
  have same : U.B.f v B' = U.B.f v B := by
    rw [lay.same,step.sites]
    change T.proj X.A v (X.B.f v B') = T.proj X.A v (X.B.f v B)
    rw [ef,Layout.Round.proj,ParitySites.flip_at (T.sites_pairwise X.A v) hs]
  apply bad B' _ ef
  refine ⟨best'.1,fun A hA => (top.2 A hA).trans ?_⟩
  rw [← sub_nonneg,(st.gate_difference same).2]
  exact sub_nonneg.mpr (best'.2 B best.1)

theorem BlockedAt.different (blk : X.BlockedAt T Y Z v) (step : X.Step T Y r)
    (tr : Y.Trace U k) (pos : U.Positive) (hist : U.PaidPath Z) :
    ∃ A, Y.Recovered Z A ∧ ∃ s ∈ T.sites X.A v, Y.B.project A v s.i = false ∧
      (∀ C, MaxWord (D v) (U.paid v) C → Y.B.project A v ≠ Y.B.f v C) ∧
      ∃ a b, a ≠ b ∧ a ≠ s.i ∧ a ≠ s.j ∧ b ≠ s.i ∧ b ≠ s.j ∧
        Y.B.project A v a ≠ Y.A v a ∧ Y.B.project A v b ≠ Y.A v b := by
  obtain ⟨A,hA,B,top,eq,s,hs,zero,bad⟩ := blk
  obtain ⟨q,lay⟩ := GateLayer.start step tr.suffix pos v
  obtain ⟨i,st⟩ := hist.stack
  have diff (C) (hC : MaxWord (D v) (U.paid v) C) : Y.B.project A v ≠ Y.B.f v C := by
    rw [← eq]
    exact lay.excludes step st top hs (by rw [eq,zero]) bad hC
  refine ⟨A,hA,s,hs,zero,diff,?_⟩
  obtain ⟨P,hP,project,_⟩ := U.lift
  have ne := diff (P v) (hP v)
  rw [← lay.same,project,tr.assignment.1] at ne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
  have mem : Y.B.project A v ∈ Y.S v := by
    rw [Y.B.dom]
    exact Finset.mem_image_of_mem _ (hA.peak v).1
  obtain ⟨b,hb,db,_⟩ := Y.exchange v _ mem _ (Y.now.peak v).1 a ha
  have away (u) (hu : Y.B.project A v u ≠ Y.A v u) : u ≠ s.i ∧ u ≠ s.j := by
    constructor
    · rintro rfl
      obtain ⟨_,l,_⟩ := T.mem_sites X.A hs
      exact hu (zero.trans (step.zero _ (T.fresh_of_left l)).symm)
    rintro rfl
    apply hu
    rw [← step.projection,step.assignment]
    exact (ParitySites.simultaneous (T.sites_pairwise X.A v) _ _ hs).2.trans
      (ParitySites.simultaneous (T.sites_pairwise X.A v) _ _ hs).2.symm
  exact ⟨a,b,hb.symm,(away _ ha).1,(away _ ha).2,(away _ db).1,(away _ db).2,ha,db⟩

theorem BlockedAt.width (blk : X.BlockedAt T Y Z v) (step : X.Step T Y r)
    (tr : Y.Trace U k) (pos : U.Positive) (hist : U.PaidPath Z) : 4 ≤ m := by
  obtain ⟨_,_,s,_,_,_,a,b,ab,ai,aj,bi,bj,_⟩ := blk.different step tr pos hist
  have h : ({a,b,s.i,s.j} : Finset (Fin m)).card = 4 := by
    simp [ab,ai,aj,bi,bj,s.distinct]
  rw [← h]
  simpa using Finset.card_le_univ ({a,b,s.i,s.j} : Finset (Fin m))

end TriangleFree.Search.Position
