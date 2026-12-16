-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBase

@[expose] public section

/-! Independent blocks of possibly unequal sizes, concatenated in order. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {l k : ℕ}

def first (X : Word (l+k)) : Word l := X ∘ Fin.castAdd k

def second (X : Word (l+k)) : Word k := X ∘ Fin.natAdd l

noncomputable def product (S : Finset (Word l)) (T : Finset (Word k)) :
    Finset (Word (l+k)) :=
  univ.filter (fun X => first X ∈ S ∧ second X ∈ T)

@[simp] theorem mem_product (S : Finset (Word l)) (T : Finset (Word k)) (X : Word (l+k)) :
    X ∈ product S T ↔ first X ∈ S ∧ second X ∈ T := by simp [product]

def sumScore (F : Word l → ℚ) (H : Word k → ℚ) (X : Word (l+k)) : ℚ :=
  F (first X) + H (second X)

end TriangleFree.Forest.Tag
