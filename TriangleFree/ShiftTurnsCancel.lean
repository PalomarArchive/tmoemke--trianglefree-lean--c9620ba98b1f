-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftTurnsBase
import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-! Internal turns cancel even when a packet visits one vertex several
times. Only unpaired ends contribute to the total absolute change. -/
namespace TriangleFree.Graph.Guard
open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ} {G : Graph n m} {X Y : Word m} {E : Finset (Fin m)}
  {R : Fin n → Fin m → Fin m → Prop} {U : Finset (Fin m)} {i : Fin n} {e f : Fin m}

theorem opposite (h : G.Guard X Y E R) (r : R i e f) :
    G.edgeShift X Y e i = -(G.edgeShift X Y f i) := by
  obtain ⟨_,_,a,b,_,c,d⟩ := h.turn i e f r
  simp [edgeShift,a,b,c,d]

theorem cancel (h : G.Guard X Y E R) (U : Finset (Fin m)) (i : Fin n) :
    (∑ e ∈ U, ∑ f ∈ U, if R i e f then G.edgeShift X Y e i else 0) = 0 := by
  let d (e f : Fin m) : ℚ := if R i e f then G.edgeShift X Y e i else 0
  have anti (e f : Fin m) : d e f = -d f e := by
    by_cases r : R i e f
    · simp [d,r,(h.pairs i).swap r,h.opposite r]
    · have r' : ¬R i f e := fun g => r ((h.pairs i).swap g)
      simp [d,r,r']
  have eq : (∑ e ∈ U, ∑ f ∈ U, d e f) = -(∑ e ∈ U, ∑ f ∈ U, d e f) := by
    conv => rhs; rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => anti e f
  change (∑ e ∈ U, ∑ f ∈ U, d e f) = 0
  linarith

theorem residue (h : G.Guard X Y E R) (U : Finset (Fin m)) (e : Fin m) (i : Fin n) :
    |G.edgeShift X Y e i - ∑ f ∈ U, if R i e f then G.edgeShift X Y e i else 0| ≤ free G R U e i := by
  by_cases g : ∃ f ∈ U, R i e f
  · rw [free,ite_eq_left g]
    obtain ⟨f,hf,r⟩ := g
    rw [sum_eq_single_of_mem f hf,ite_eq_left r,sub_self,abs_zero]
    intro a _ ne
    exact ite_eq_right (fun k => ne ((h.pairs i).unique k r))
  · have z : ∀ f ∈ U, ¬ R i e f := fun f hf r => g ⟨f,hf,r⟩
    rw [free,ite_eq_right g,sum_eq_zero (fun f hf => ite_eq_right (z f hf)),sub_zero]
    unfold edgeShift incidence
    split <;> cases X e <;> cases Y e <;> norm_num [bit]

theorem integral (G : Graph n m) (X Y : Word m) (U : Finset (Fin m)) (i : Fin n) :
    ∃ t : ℤ, (∑ e ∈ U, G.edgeShift X Y e) i = t := by
  have ex (e : Fin m) : ∃ t : ℤ, G.edgeShift X Y e i = t := by
    refine ⟨(if (G.edge e).1 = i ∨ (G.edge e).2 = i then 1 else 0) *
      ((if X e then 1 else 0) - (if Y e then 1 else 0)), ?_⟩
    simp [edgeShift,incidence,bit,apply_ite Int.cast]
  choose t ht using ex
  exact ⟨∑ e ∈ U, t e, by simp only [Finset.sum_apply,ht,Int.cast_sum]⟩

theorem short (h : G.Guard X Y E R) (cost : charge G R U ≤ 2) :
    Forest.Step (∑ e ∈ U, G.edgeShift X Y e) := by
  refine ⟨integral G X Y U, le_trans ?_ cost⟩
  rw [charge,sum_comm (s := U)]
  apply sum_le_sum
  intro i _
  rw [Finset.sum_apply,← sub_zero (∑ e ∈ U, G.edgeShift X Y e i),← h.cancel U i,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => h.residue U e i)

end
end TriangleFree.Graph.Guard
