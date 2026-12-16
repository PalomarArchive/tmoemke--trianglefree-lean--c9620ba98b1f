-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchState

@[expose] public section

/-!
One reversal within a batch. All zero rows still agree after the
step, including tied rows yet to be processed. The global agreement
condition for ordinary wires is deliberately absent.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {π : Fin n → Finset (GateKey m)}
    {r : Port n m} {T : X.L.Round k}

def Retain (Z V : Position W D K) :=
  ∀ v B, MaxWord (D v) (Z.paid v) B → Z.B.f v B = Z.A v → MaxWord (D v) (V.paid v) B

theorem LiveSegment.retain {d : Port n m → ℝ} {t : ℝ} (seg : Z.LiveSegment d t) :
    Z.Retain (Z.refresh (seg.keep t seg.positive.le le_rfl)) :=
  fun v B top eq => seg.keep_reference v B top eq t seg.positive.le le_rfl

namespace BatchState
variable (s : Y.BatchState Z V) (step : X.Step T Y r)
include s step

theorem agrees (zero : s.q r = 0) {A f}
    (restore : Reopened (X := X) T Y s.A s.c A f)
    (act : Active X.L X.S X.G (X.p - Y.p + s.q) A f) :
    (X.refresh act).ZeroAgreement := by
  intro g hg p hp hz a ha
  change A a.1 a.2 = f a
  change g ∈ X.L.groups at hg
  by_cases live : g ∈ T.untouched
  · have eq := step.reopen_price s.now.funds zero hg hp
    rw [ite_eq_left live] at eq
    have old := s.zero g (step.untouched_group live) p hp (eq.symm.trans hz) a ha
    rw [restore.exterior _ (T.untouched_away live ha),restore.kept _ live _ ha]
    exact old
  exact restore.restored _ hg live _ ha

theorem pop (tail : Y.GateStack π Z) (keep : Z.Retain V)
    (vanish : V.payment.fee (T.newRow X.B X.A X.c) = 0)
    (rev : ∀ v C, MaxWord (D v) (Z.paid v) C → Y.B.f v C = Y.B.project s.lift v →
      ∀ a ∈ T.sites X.A v, Y.B.project s.lift v a.i = false →
        ∃ C', MaxWord (D v) (Z.paid v) C' ∧ X.B.f v C' = flip (X.B.f v C) a.i a.j) :
    Nonempty (X.BatchState Z V) := by
  have zero := s.row_zero step vanish
  obtain ⟨A,f,restore,B,peak,here,proj⟩ :=
    step.batch_lift s.now s.top rev s.here (s.zero.one _ step.fresh_group _ step.root zero)
  have old : Z.B.project B = Z.A := by
    obtain ⟨_,stack⟩ := tail.stack
    exact (stack.same_above (proj.trans s.here.symm)).1.trans s.before
  have act : Active X.L X.S X.G (X.p - Y.p + s.q) A f := by
    refine ⟨step.reopen_funds s.now.funds zero,fun v => ?_,restore.single⟩
    have now := keep v _ (peak v) (congrFun old v)
    rw [← s.scores] at now
    have hx := ((step.fiber_before s.now v).tight now).1
    rw [← X.B.dom,step.reopen_score s.now.funds zero] at hx
    rw [← here]
    exact hx
  have equal := s.zero _ step.fresh_group _ step.root zero
  have faults : (Y.refresh s.now).SameFaults (X.refresh act) :=
    step.faults_at rfl rfl equal restore
  exact ⟨_,_,_,act,B,peak,old,here,s.agrees step zero restore act,
    s.faults.chain faults,(step.reopen_paid s.now zero act).trans s.scores,
    (step.reopen_value s.now zero act).trans s.cap,fun a ha =>
      (step.reopen_fees s.now zero act a ha).trans
        (s.fees a (by rw [step.row]; exact Finset.mem_insert_of_mem ha))⟩

end BatchState
end TriangleFree.Search.Position
