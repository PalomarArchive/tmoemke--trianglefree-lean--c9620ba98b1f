-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeTriangleSlots

@[expose] public section

/-! Edges are indexed by their opposite vertex. The price at each slot
is half the sum of the three edge weights minus the weight opposite it.
No assumption on the signs of the weights is necessary. -/
namespace TriangleFree.TriangleGate
open Finset

def edges (a b c : Bool) : Word 3 := fun i =>
  if i = 0 then a else if i = 1 then b else c

def deg (Z : Word 3) : Counts := triple
  ((Z 1).toNat + ((Z 2).toNat : ℤ))
  ((Z 0).toNat + ((Z 2).toNat : ℤ))
  ((Z 0).toNat + ((Z 1).toNat : ℤ))

def Proper (Z : Word 3) := Z 0 = false ∨ Z 1 = false ∨ Z 2 = false

theorem realizes {x : Counts} (h : valid x) : ∃ Z, Proper Z ∧ deg Z = x := by
  rcases list_valid h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨edges false false false,.inl rfl,rfl⟩
  · exact ⟨edges false false true,.inl rfl,rfl⟩
  · exact ⟨edges false true false,.inl rfl,rfl⟩
  · exact ⟨edges true false false,.inr (.inl rfl),rfl⟩
  · exact ⟨edges false true true,.inl rfl,rfl⟩
  · exact ⟨edges true false true,.inr (.inl rfl),rfl⟩
  · exact ⟨edges true true false,.inr (.inr rfl),rfl⟩

theorem valid_degree {Z : Word 3} (h : Proper Z) : valid (deg Z) := by
  cases a : Z 0 <;> cases b : Z 1 <;> cases c : Z 2 <;>
    simp [deg,a,b,c,Proper] at h ⊢ <;> decide

def prices (w : Vec 3) : Vec 3 := fun i => (w 0 + w 1 + w 2) / 2 - w i

def payment (w : Vec 3) (x : Counts) : ℚ := ∑ i, prices w i * x i

theorem payment_degree (w : Vec 3) (Z : Word 3) : payment w (deg Z) = value w Z := by
  have eq (b : Bool) : (b.toNat : ℚ) = bit b := by cases b <;> simp [bit]
  rw [payment, value, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [deg, triple, prices]
  norm_num
  simp only [eq]
  ring

variable {m : ℕ} (r : Fin m → Fin 3)

theorem payment_loads (w : Vec 3) (X : Word m) :
    payment w (loads r X) = value (fun i => prices w (r i)) X := by
  simp only [payment, loads, Int.cast_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases X i <;> simp [bit]

theorem value_equation (w : Vec 3) {X : Word m} {Z : Word 3} (eq : loads r X = deg Z) :
    value (fun i => prices w (r i)) X = value w Z := by
  rw [← payment_loads,eq,payment_degree]

end TriangleFree.TriangleGate
