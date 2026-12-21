-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyRoundBase
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Record the nonnegative tag in one extra coordinate. A conformal
partition of the lifted changes respects the tag budget and stays
conformal on every subcollection of the original changes. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n : ℕ} {ι : Type} {d : ι → Vec n} {q : ι → ℕ}

private def lift (z : Vec n) (k : ℕ) : Vec (n+1) := Fin.cons (k : ℚ) z

private theorem lift_step {z : Vec n} {k : ℕ} : Step (lift z k) ↔ Short z k := by
  have bound : (∑ i, |lift z k i|) = (∑ i, |z i|) + (k : ℚ) := by
    rw [Fin.sum_univ_succ,add_comm]
    simp [lift]
  rw [Step,Short,bound]
  refine and_congr_left' ?_
  constructor
  · intro h i
    simpa only [lift,Fin.cons_succ] using h i.succ
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨k,by simp [lift]⟩
    · simpa only [lift,Fin.cons_succ] using h j

private theorem lift_sum (U : Finset ι) :
    (∑ a ∈ U, lift (d a) (q a)) = lift (∑ a ∈ U, d a) (∑ a ∈ U, q a) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [lift,Finset.sum_apply]

variable [DecidableEq ι] [Fintype ι]

theorem round (small : ∀ a, Short (d a) (q a)) :
    ∃ B : Finset (Finset ι), B.biUnion id = univ ∧
      Set.PairwiseDisjoint (B : Set (Finset ι)) id ∧
      (∀ U ∈ B, Short (∑ a ∈ U, d a) (∑ a ∈ U, q a)) ∧
      ∀ D ⊆ B, Fits (∑ a ∈ D.biUnion id, d a) (∑ a, d a) := by
  obtain ⟨B,p,fits⟩ := Fuse.round (d := fun a => lift (d a) (q a))
    fun a => lift_step.mpr (small a)
  refine ⟨B,p.cover,p.separate,?_,?_⟩
  · intro U hu
    exact lift_step.mp (lift_sum U ▸ p.short U hu)
  intro D sub i
  have part : Set.PairwiseDisjoint (D : Set (Finset ι)) id :=
    fun _ hu _ hv ne => p.separate (sub hu) (sub hv) ne
  let f (U : Finset ι) : ℚ := (∑ a ∈ U, d a) i
  have eq : (∑ U ∈ B \ D, f U) + (∑ U ∈ D, f U) = (∑ a, d a) i := by
    rw [sum_sdiff sub,← p.cover,sum_biUnion p.separate,Finset.sum_apply]
    rfl
  have ok (U : Finset ι) (hu : U ∈ B) :
      min 0 ((∑ a, d a) i) ≤ f U ∧ f U ≤ max 0 ((∑ a, d a) i) := by
    simpa only [Finset.sum_apply,lift,Fin.cons_succ,f] using fits U hu i.succ
  have selected : (∑ a ∈ D.biUnion id, d a) i = ∑ U ∈ D, f U := by
    rw [sum_biUnion part,Finset.sum_apply]
    rfl
  rw [selected]
  rcases le_total 0 ((∑ a, d a) i) with pos|neg
  · rw [min_eq_left pos,max_eq_right pos]
    have nn (U : Finset ι) (hu : U ∈ B) : 0 ≤ f U := by
      simpa only [min_eq_left pos] using (ok U hu).1
    have rest : 0 ≤ ∑ U ∈ B \ D, f U :=
      sum_nonneg fun U hu => nn U (mem_sdiff.mp hu).1
    exact ⟨sum_nonneg fun U hu => nn U (sub hu), (le_add_of_nonneg_left rest).trans eq.le⟩
  · rw [min_eq_right neg,max_eq_left neg]
    have np (U : Finset ι) (hu : U ∈ B) : f U ≤ 0 := by
      simpa only [max_eq_left neg] using (ok U hu).2
    have rest : ∑ U ∈ B \ D, f U ≤ 0 :=
      sum_nonpos fun U hu => np U (mem_sdiff.mp hu).1
    exact ⟨eq.ge.trans (add_le_of_nonpos_left rest),sum_nonpos fun U hu => np U (sub hu)⟩

end TriangleFree.Forest.Tag
