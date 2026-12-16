-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBase

@[expose] public section

namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ}

theorem load_natural (f : Fin l → Fin n) (X : Word l) (v : Fin n) :
    ∃ t : ℕ, load f X v = t := by
  refine ⟨∑ a, if v = f a then (X a).toNat else 0,?_⟩
  rw [load,Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  cases X a <;> simp [slot,bit]

theorem load_miss (f : Fin l → Fin n) (X : Word l) (v : Fin n)
    (miss : load f X v = 0) (a : Fin l) : slot (f a) v * bit (X a) = 0 := by
  have pos (i : Fin l) (_ : i ∈ (univ : Finset (Fin l))) :
      0 ≤ slot (f i) v * bit (X i) :=
    mul_nonneg (slot_nonneg _ _) (by cases X i <;> simp [bit])
  exact le_antisymm ((single_le_sum pos (mem_univ a)).trans_eq miss) (pos a (mem_univ a))

end TriangleFree.Forest.Tag
