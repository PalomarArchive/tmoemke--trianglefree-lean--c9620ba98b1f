-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpBits

@[expose] public section

namespace TriangleFree

namespace Lp

/-- Dimension headers use unary notation and a terminating zero bit. -/
def dimension (n : ℕ) : List Bool := List.replicate n true ++ [false]

def readDimension : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: s => some (0,s)
  | true :: s => (readDimension s).map fun p => (p.1+1,p.2)

theorem dimension_length (n : ℕ) : (dimension n).length = n+1 := by simp [dimension]

theorem readDimension_append (n : ℕ) (s : List Bool) :
    readDimension (dimension n ++ s) = some (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show dimension (n+1) = true :: dimension n by
      simp only [dimension,List.replicate_succ,List.cons_append]]
    rw [List.cons_append,readDimension,ih]
    rfl

variable {α : Type} {n : ℕ}

/-- Write a block in index order. There is no stored length here,
since the dimensions are already in the header. -/
def block (write : α → List Bool) (x : Fin n → α) : List Bool :=
  (List.ofFn x).flatMap write

def readBlock (read : List Bool → Option (α × List Bool)) :
    (n : ℕ) → List Bool → Option ((Fin n → α) × List Bool)
  | 0, s => some (Fin.elim0,s)
  | n+1, s => do
    let (a,t) ← read s
    let (tail,u) ← readBlock read n t
    return (Fin.cons a tail,u)

theorem block_succ (write : α → List Bool) (x : Fin (n+1) → α) :
    block write x = write (x 0) ++ block write (fun i => x i.succ) := by
  rw [block,List.ofFn_succ,List.flatMap_cons]
  rfl

theorem readBlock_append (write : α → List Bool) (read : List Bool → Option (α × List Bool))
    (ok : ∀ a s, read (write a ++ s) = some (a,s)) (x : Fin n → α) (s : List Bool) :
    readBlock read n (block write x ++ s) = some (x,s) := by
  induction n with
  | zero =>
    have e : x = Fin.elim0 := funext fun i => i.elim0
    rw [e]
    rfl
  | succ n ih =>
    have e : Fin.cons (α := fun _ => α) (x 0) (fun i => x i.succ) = x := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rw [Fin.cons_zero]
      intro j
      rw [Fin.cons_succ]
    simp only [block_succ,List.append_assoc,readBlock,ok,Option.bind_eq_bind,
      Option.bind_some,ih,Option.pure_def,e]

theorem block_length (write : α → List Bool) (size : α → ℕ)
    (bound : ∀ a, (write a).length ≤ 3 * size a) (x : Fin n → α) :
    (block write x).length ≤ 3 * ∑ i, size (x i) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block_succ,List.length_append,Fin.sum_univ_succ,mul_add]
    exact Nat.add_le_add (bound _) (ih _)

end Lp

end TriangleFree
