-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnsDormant
public import TriangleFree.TurnsStep

@[expose] public section

/-!
Between two changes of the reached set, the ordinary rates, ownership
and selected marks stay fixed. A new positive turn forces the set of
decreasing dormant centers to shrink strictly.
-/

namespace TriangleFree.Search
namespace Dormant
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  {P C : Type*} [DecidableEq P] [DecidableEq C]
  {M N : Dormant 𝕂 P C} {D E : Finset C}

/-- The turn relation may change while all inputs to the rate formula stay fixed. -/
structure SameInputs (M N : Dormant 𝕂 P C) : Prop where
  owner : M.owner = N.owner
  selected : M.selected = N.selected
  base : M.base = N.base

theorem SameInputs.rates_eq (same : M.SameInputs N) (A : Finset C) (p : P) :
    M.rates A p = N.rates A p := by
  simp only [rates, same.owner, same.selected, same.base]

/-- Every partial recomputation stays inside the previous final set.
An old neutral partner would have to be negative already at the first
addition of a previously neutral center. Negativity is monotone. -/
theorem recompute_subset (same : M.SameInputs N) (old : M.Finished D)
    (keep : ∀ p q, M.turn p q → M.rates D p + M.rates D q = 0 → N.turn p q)
    (run : N.Run E) : E ⊆ D := by
  induction run with
  | start => exact Finset.empty_subset _
  | @step A c _ _ ready ih =>
    refine Finset.insert_subset ?_ ih
    obtain ⟨q,ht,he⟩ := M.neutral old c
    have edge := keep _ _ ht he
    rw [same.selected] at edge
    have neg : M.rates A q = -1 := (same.rates_eq A q).trans (ready q edge)
    by_contra hc
    rw [M.selected_rate, ite_eq_right hc, M.neg_mono ih neg] at he
    simp at he

/-- If the sets were equal, the recomputed rate of the new turn would
still be positive, contrary to nonpositivity on the new turn graph. -/
theorem shrink (same : M.SameInputs N) (old : M.Finished D) (new : N.Finished E)
    (keep : ∀ p q, M.turn p q → M.rates D p + M.rates D q = 0 → N.turn p q)
    (gain : ∃ p q, N.turn p q ∧ 0 < M.rates D p + M.rates D q) :
    E ⊂ D := by
  have sub := recompute_subset same old keep new.1
  refine ⟨sub, fun back => ?_⟩
  obtain ⟨p,q,ht,hr⟩ := gain
  rw [Finset.Subset.antisymm back sub, same.rates_eq, same.rates_eq] at hr
  exact hr.not_ge (N.turn_nonpos new.1 ht)

end Dormant

namespace Sweep
open Dual
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  {n m k : ℕ} {C : Type*} [DecidableEq C]
  {B : Sweep 𝕂 n m k} {S : Domain n m} {F : Table n m 𝕂} {X : Assignment n m}
  {t : 𝕂} {M N : Dormant 𝕂 (Port n m) C} {D E : Finset C}

/-- In a simultaneous price step without a charge event the two turn
hypotheses of the shrink lemma follow from the gate tables themselves. -/
theorem Segment.shrink (seg : B.Segment S F X t) (noFee : ¬ B.Vanishes t)
    (same : M.SameInputs N) (old : M.Finished D) (new : N.Finished E)
    (initial : ∀ v, M.AtGate (fun i => (v,i)) (S v) (F v) (X v))
    (final : ∀ v, N.AtGate (fun i => (v,i)) (S v) (motion (F v) (B.prices v) t) (X v))
    (rates : ∀ v i, rate (B.prices v) (X v) i = M.rates D (v,i)) :
    E ⊂ D := by
  apply Dormant.shrink same old new
  · rintro ⟨v,i⟩ q ht hr
    obtain ⟨j,rfl,hij⟩ := (initial v).2 i q ht
    rw [← rates, ← rates] at hr
    have hx : MaxWord (S v) (F v) (X v) := by
      simpa [MaxWord, motion] using seg.keep 0 le_rfl seg.positive.le v
    exact (final v).1 i j (neutral_turn hx hij hr (seg.keep t seg.positive.le le_rfl v))
  · obtain ⟨v,i,j,hij,_,hr⟩ := seg.event.resolve_left noFee
    rw [rates, rates] at hr
    exact ⟨(v,i),(v,j),(final v).1 i j hij,hr⟩

end Sweep
end TriangleFree.Search
