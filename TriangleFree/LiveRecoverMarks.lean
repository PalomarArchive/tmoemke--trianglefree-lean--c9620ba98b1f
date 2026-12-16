-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverTail

@[expose] public section

/-!
When a contraction misses a real gate, its outputs stay unchanged.
Its marks in a single active group stay together, even if the group
is absorbed at a different gate.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {v : Fin n} (none : ∀ i, T.away (v,i))

include step none

theorem gate_marks {g} (hg : g ∈ X.L.groups) :
    ∃ h ∈ Y.L.groups, ∀ i, (v,i) ∈ g → (v,i) ∈ h ∧ Y.p (v,i) ≤ X.p (v,i) := by
  by_cases kept : ∀ j, T.visit j ≠ some g
  · have old := T.mem_untouched.mpr ⟨hg,kept⟩
    refine ⟨g,by rw [step.layout]; exact (T.mem_next step.pos).mpr (.inr old),?_⟩
    intro i hi
    have away : (v,i) ∉ T.fresh := fun hm => Finset.disjoint_left.mp (T.fresh_apart old) hm hi
    exact ⟨hi,(step.prices.keep _ (none i) away).le⟩
  obtain ⟨j,hj⟩ := not_forall.mp kept
  refine ⟨T.fresh,by rw [step.layout]; exact (T.mem_next step.pos).mpr (.inl rfl),?_⟩
  intro i hi
  have inherited : (v,i) ∈ T.fresh := by
    refine T.mem_fresh.mpr ⟨j,?_⟩
    rw [T.group_center (not_not.mp hj)]
    exact Finset.mem_filter.mpr ⟨hi,none i⟩
  exact ⟨inherited,(step.prices.fresh _ inherited).trans_le (X.now.funds.nonneg _ ⟨g,hg,hi⟩)⟩

theorem gate_map : Y.B.f v = X.B.f v := by
  funext U i
  rw [step.sites]
  exact T.project_outside X.A (fun w => X.B.f w U) (v,i) (none i)

end TriangleFree.Search.Position.Step
