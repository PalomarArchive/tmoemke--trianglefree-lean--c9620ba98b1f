-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleFrozen
public import TriangleFree.HeightLift
public import TriangleFree.LiveHistory

@[expose] public section

/-!
The stored table at every prefix of a forward history has the
stronger evenness property with all center equations omitted.
Only the groups retained through the next contraction have to be
exempted when we add the prices frozen by that contraction.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}

theorem Step.freeRegular (step : X.Step T Y r)
    (reg : X.L.FreeRegular X.S X.G X.L.groups) :
    Y.L.FreeRegular Y.S Y.G Y.L.groups := by
  have old : X.L.FreeRegular X.S X.G T.untouched :=
    reg.mono (fun _ hg _ => hg)
  have frozen : X.L.FreeRegular X.S (shift X.G (X.p - Y.p)) T.untouched :=
    old.shift step.prices.old.legal (fun _ _ hg _ hp => step.frozen_off hg hp)
  rw [step.layout,step.domain,step.stored]
  exact (T.freeRegular_next step.pos step.allowed.gate step.allowed.last
    step.certified_frozen frozen).mono (fun _ hg _ => Finset.mem_insert.mpr ((T.mem_next step.pos).mp hg))

theorem Stack.freeRegular (path : X.Stack Y k)
    (reg : X.L.FreeRegular X.S X.G X.L.groups) :
    Y.L.FreeRegular Y.S Y.G Y.L.groups := by
  induction path with
  | start => exact reg
  | move _ _ ih => exact ih
  | push _ step ih => exact step.freeRegular ih

theorem PaidPath.freeRegular (path : X.PaidPath Y) (base : X.L.groups = ∅) :
    Y.L.FreeRegular Y.S Y.G Y.L.groups := by
  obtain ⟨_,stack⟩ := path.stack
  apply stack.freeRegular
  rw [base]
  exact X.B.regular.free

theorem PaidPath.even (path : X.PaidPath Y) (base : X.L.groups = ∅)
    {x : Port n m → ℤ} (var : Changes Y.S Y.G x 0)
    (wire : ∀ p, x p = x (Y.L.wire p)) (p) : Even (x p) :=
  path.freeRegular base x var wire (fun _ h no => (no h).elim) p

end TriangleFree.Search.Position
