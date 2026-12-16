-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftPacket

@[expose] public section

/-! Charge each edge of a packet only at its endpoints whose prescribed
mate has not yet joined the packet. A crossing turn saves two charges. -/
namespace TriangleFree.Graph.Guard
open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ} {G : Graph n m} {X Y : Word m} {E : Finset (Fin m)}
  {R : Fin n → Fin m → Fin m → Prop} {U V : Finset (Fin m)} {i : Fin n} {e f : Fin m}

def free (G : Graph n m) (R : Fin n → Fin m → Fin m → Prop)
    (U : Finset (Fin m)) (e : Fin m) (i : Fin n) : ℚ :=
  if ∃ f ∈ U, R i e f then 0 else G.incidence i e

def charge (G : Graph n m) (R : Fin n → Fin m → Fin m → Prop)
    (U : Finset (Fin m)) : ℚ :=
  ∑ e ∈ U, ∑ i, free G R U e i

theorem single (G : Graph n m) (R : Fin n → Fin m → Fin m → Prop) (e : Fin m) :
    charge G R {e} ≤ 2 := by
  rw [charge,sum_singleton]
  have pay : (∑ i, G.incidence i e) = 2 := by
    have eq (i : Fin n) : G.incidence i e =
        (if i = (G.edge e).1 then 1 else 0) + (if i = (G.edge e).2 then 1 else 0) := by
      by_cases h : i = (G.edge e).1
      · subst i
        simp [incidence,(G.ordered e).ne]
      · simp [incidence, Ne.symm h,h,eq_comm]
    simp [eq,sum_add_distrib]
    norm_num
  rw [← pay]
  apply sum_le_sum
  intro i _
  unfold free
  split
  · unfold incidence; split <;> norm_num
  · exact le_rfl

theorem free_mono (G : Graph n m) (R : Fin n → Fin m → Fin m → Prop)
    (sub : U ⊆ V) (e : Fin m) (i : Fin n) :
    free G R V e i ≤ free G R U e i := by
  unfold free
  by_cases hu : ∃ f ∈ U, R i e f
  · obtain ⟨f,hf,r⟩ := hu
    rw [ite_eq_left (show ∃ g ∈ V, R i e g from ⟨_,sub hf,r⟩),
        ite_eq_left (show ∃ g ∈ U, R i e g from ⟨_,hf,r⟩)]
  · rw [ite_eq_right hu]
    split
    · unfold incidence; split <;> norm_num
    · exact le_rfl

theorem saves (h : G.Guard X Y E R) (sub : U ⊆ V) (he : e ∈ U) (hf : f ∈ V)
    (out : f ∉ U) (r : R i e f) :
    (∑ g ∈ U, ∑ j, free G R V g j) + 1 ≤ charge G R U := by
  have old : free G R U e i = 1 := by
    have neg : ¬∃ g ∈ U, R i e g := by
      rintro ⟨g,hg,k⟩
      exact out ((h.pairs i).unique k r ▸ hg)
    rw [free,ite_eq_right neg]
    exact (h.turn i e f r).2.2.1
  have new : free G R V e i = 0 := by
    rw [free,ite_eq_left (show ∃ g ∈ V, R i e g from ⟨_,hf,r⟩)]
  have strict : (∑ j, free G R V e j) + 1 ≤ ∑ j, free G R U e j := by
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (free G R U e) (mem_univ i),old,new,add_zero]
    exact add_le_add_left (sum_le_sum fun j _ => free_mono G R sub e j) _
  rw [charge,← sum_erase_add _ _ he,← sum_erase_add _ (fun g => ∑ j, free G R U g j) he,add_assoc]
  exact add_le_add (sum_le_sum fun g _ => sum_le_sum fun j _ => free_mono G R sub g j) strict

theorem merge (h : G.Guard X Y E R) (dis : Disjoint U V) (he : e ∈ U) (hf : f ∈ V)
    (r : R i e f) (lo : charge G R U ≤ 2) (hi : charge G R V ≤ 2) :
    charge G R (U ∪ V) ≤ 2 := by
  have a := h.saves (subset_union_left (s₁ := U) (s₂ := V)) he (mem_union_right _ hf)
    (fun l => disjoint_left.mp dis l hf) r
  have b := h.saves (subset_union_right (s₁ := U) (s₂ := V)) hf (mem_union_left _ he)
    (fun l => disjoint_left.mp dis he l) ((h.pairs i).swap r)
  rw [charge,sum_union dis]
  linarith

end
end TriangleFree.Graph.Guard
