-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectHub
public import TriangleFree.CollectTransfer

@[expose] public section

/-! A sequence of hub projections. At a fresh vertex all previous
projections leave its old load unchanged. A linear price on the final
loads can then be added directly on the terminal bits. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ} {α : Type} {D : α → Prop} {cnt : α → Fin n → ℕ} {val : α → ℚ}

theorem unit_price (T : Finset (Fin n)) (price : Vec n) (loc : Fin l → Fin n) (X : Word l) :
    pay (fun j => ∑ i ∈ T, price i * slot (loc j) i) X =
      ∑ i ∈ T, price i * (units loc X i : ℚ) := by
  simp only [pay,units_cast,load,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  rfl

theorem Realizes.price (r : Realizes D cnt val) (T : Finset (Fin n)) (price : Vec n) :
    Realizes D cnt (fun a => (∑ i ∈ T, price i * (cnt a i : ℚ)) + val a) := by
  obtain ⟨k,⟨t⟩⟩ := r
  let p := fun j => ∑ i ∈ T, price i * slot (t.loc j) i
  have eq (X : Word k) : adjust t.F p X =
      (∑ i ∈ T, price i * (units t.loc X i : ℚ)) + t.F X := by
    rw [adjust,unit_price T price t.loc,add_comm]
  refine ⟨k,⟨⟨t.loc,t.S,adjust t.F p,exchange_adjust t.exchange p,?_,?_⟩⟩⟩
  · intro a ha
    obtain ⟨X,hx,load,le⟩ := t.read a ha
    refine ⟨X,hx,load,?_⟩
    rw [eq,load]
    exact add_le_add_right le _
  · intro X hx
    obtain ⟨a,ha,load,le⟩ := t.write X hx
    refine ⟨a,ha,load,?_⟩
    rw [eq,load]
    exact add_le_add_right le _

theorem Realizes.hub (r : Realizes D cnt val) (v : Fin n) :
    Realizes (fun a : α × Fin 3 => D a.1 ∧ Even (cnt a.1 v + a.2.val))
      (fun a => Function.update (cnt a.1) v a.2.val) (fun a => val a.1) := by
  obtain ⟨k,⟨t⟩⟩ := r
  exact ⟨k+2,t.hub v⟩

theorem Realizes.hubs (r : Realizes D cnt val) (T : Finset (Fin n)) :
    Realizes (fun a : α × (Fin n → Fin 3) => D a.1 ∧ ∀ i ∈ T, Even (cnt a.1 i + (a.2 i).val))
      (fun a i => if i ∈ T then (a.2 i).val else cnt a.1 i) (fun a => val a.1) := by
  induction T using Finset.induction_on with
  | empty =>
    apply r.transfer
    · rintro ⟨a,u⟩ ⟨ha,_⟩
      exact ⟨a,ha,by simp,le_rfl⟩
    · intro a ha
      exact ⟨(a,fun _ => 0),by simp [ha],by simp,le_rfl⟩
  | @insert v T fresh ih =>
    apply (ih.hub v).transfer
    · rintro ⟨a,u⟩ ⟨ha,even⟩
      refine ⟨((a,u),u v),⟨⟨ha,fun i hi => even i (mem_insert_of_mem hi)⟩,?_⟩,?_,le_rfl⟩
      · simpa only [fresh,↓reduceIte] using even v (mem_insert_self _ _)
      · funext i
        by_cases eq : i = v <;> simp [eq]
    · rintro ⟨⟨a,u⟩,t⟩ ⟨⟨ha,even⟩,atv⟩
      refine ⟨(a,Function.update u v t),⟨ha,?_⟩,?_,le_rfl⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · simpa only [Function.update_self,fresh,↓reduceIte] using atv
        have ne : i ≠ v := fun eq => fresh (eq ▸ hi)
        simpa only [Function.update_of_ne ne] using even i hi
      · funext i
        by_cases eq : i = v <;> simp [eq]

end TriangleFree.Forest.Tag
