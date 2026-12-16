-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathOff

@[expose] public section

/-! Append a new root of fee zero, retaining all lower path bonuses. -/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {m h : ℕ} {α : Type}

def grow (f : Fin (h+1) → α) (a : α) (i : Fin (h+2)) : α :=
  if H : i.val < h+1 then f ⟨i.val,H⟩ else a

theorem grow_old (f : Fin (h+1) → α) (a : α) (i : Fin (h+1)) :
    grow f a i.castSucc = f i := by simp [grow,i.isLt]

theorem grow_end (f : Fin (h+1) → α) (a : α) :
    grow f a (Fin.last (h+1)) = a := by simp [grow]

theorem fees_grow (F : Word m → ℝ) (P : Fin (h+1) → Finset (Fin m)) (b : Word (h+1))
    (a : Prices ℝ (h+1)) (Q : Finset (Fin m)) (c : Bool) :
    withFees F (grow P Q) (grow b c) (grow a 0) = withFees F P b a := by
  funext U
  rw [withFees,Fin.sum_univ_castSucc,withFees]
  simp only [siteBit,grow_old,grow_end,zero_mul,add_zero]

theorem site_grow (P : Finset (Fin m)) (j : Fin m) (out : ZMod 2) (b c : Bool)
    (U : Word m) (hj : j ∉ P) (eq : (if b then (1:ZMod 2) else 0) + parity P U = out) :
    (if xor c b then (1:ZMod 2) else 0) + parity (insert j P) U =
      (if c then 1 else 0) + (out + (if U j then 1 else 0)) := by
  have bit : (if xor c b then (1:ZMod 2) else 0) =
      (if c then 1 else 0) + (if b then 1 else 0) := by cases b <;> cases c <;> decide
  rw [bit,← eq,parity,Finset.sum_insert hj,parity]
  abel

end TriangleFree.Search.Position
