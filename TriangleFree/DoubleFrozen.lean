-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Transition

@[expose] public section

/-!
The stored table freezes only the prices at the consumed arguments
and the charges of absorbed centers. Witnesses for the cycle are
therefore neutral in this table even with every live price omitted.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {A : Assignment n m}
    {L : Layout (Port n m)} {T : L.Round k} {c : Port n m → Bool}

theorem Layout.Round.Certified.remove_live {q : Port n m → ℝ}
    (cert : T.Certified A S (shift G q) c)
    (hidden : ∀ a, ¬T.away a → q a = 0) : T.Certified A S G c := by
  intro i
  let d := fun p => T.C.pivot (directions A c) i (.inl p)
  have pay : price q d = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h : T.away p
    · simp [d,CycleOdd.Trace.pivot,unit,(h i).1,(h i).2]
    rw [hidden p h,mul_zero]
  have var : Changes S (shift G q) d 0 := (cert i).1
  refine ⟨?_,(cert i).2⟩
  change Changes S G d 0
  simpa only [pay,sub_zero] using var.undo

namespace Position.Step
variable {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {R : X.L.Round k} {r : Port n m}
    (step : X.Step R Y r)
include step

theorem certified_frozen : R.Certified X.A X.S (shift X.G (X.p - Y.p)) X.c := by
  refine Layout.Round.Certified.remove_live ?_ step.prices.hidden
  rw [shift_add,sub_add_cancel]
  exact R.certify X.now.peak step.allowed.turns

theorem frozen_off {g : Finset (Port n m)} (old : g ∈ R.untouched) {p : Port n m}
    (hp : p ∈ g) : (X.p - Y.p) p = 0 := by
  rw [Pi.sub_apply,step.prices.keep p (R.untouched_away old hp)
    (fun h => Finset.disjoint_left.mp (R.fresh_apart old) h hp),sub_self]

end Position.Step
end TriangleFree.Search
