-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookState

@[expose] public section

namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ} {α : Type}

def units (loc : Fin l → Fin n) (X : Word l) (v : Fin n) : ℕ :=
  ∑ i, if loc i = v then (X i).toNat else 0

theorem units_cast (loc : Fin l → Fin n) (X : Word l) (v : Fin n) :
    (units loc X v : ℚ) = load loc X v := by
  rw [units,load,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by cases X i <;> simp [bit,slot,eq_comm]

structure TableRep (D : α → Prop) (cnt : α → Fin n → ℕ) (val : α → ℚ) (l : ℕ) where
  loc : Fin l → Fin n
  S : Finset (Word l)
  F : Word l → ℚ
  exchange : Exchange S F
  read : ∀ a, D a → ∃ X ∈ S, cnt a = units loc X ∧ val a ≤ F X
  write : ∀ X ∈ S, ∃ a, D a ∧ cnt a = units loc X ∧ F X ≤ val a

def Realizes (D : α → Prop) (cnt : α → Fin n → ℕ) (val : α → ℚ) : Prop :=
  ∃ l, Nonempty (TableRep D cnt val l)

end TriangleFree.Forest.Tag
