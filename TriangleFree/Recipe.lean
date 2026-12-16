-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.History

@[expose] public section

/-!
Instructions for a round of disjoint merges on the current frontier.
A site makes one new test. A center contributes the surviving tests
of its old row. Neither the number of sites nor that of centers is fixed.
-/
namespace TriangleFree.Dual

structure Recipe {n m k : ℕ} (W : Wires n m) (H : Family n m) (A : Row n m)
    (L R : Fin k → Test n m) (x y : Fin k → ZMod 2) (next : Equiv.Perm (Fin k))
    (real : Fin k → Prop) (out : Fin k → Row n m) : Prop where
  history : History W H A
  size : ∀ t ∈ A, t.2.1.Nonempty
  site : ∀ i, real i → L i ∈ A ∧ R i ∈ A ∧ L i ≠ R i ∧ (L i).1 = (R i).1 ∧
    out i = {joinTest (L i) (R i) (x i + y i)}
  separate : ∀ i j, real i → real j → i ≠ j →
    L i ≠ L j ∧ L i ≠ R j ∧ R i ≠ R j
  center : ∀ i, ¬real i → Visit H (L i) (R i) (x i + y i) (out i)
  live : ∀ i, ¬real i → ∀ t ∈ out i, t ∈ A ∧
    ∀ j, real j → t ≠ L j ∧ t ≠ R j
  apart : ∀ i j, ¬real i → ¬real j → i ≠ j → Disjoint (out i) (out j)
  wires : ∀ B, Agrees W B → ∀ i, readTest B (R i) = readTest B (L (next i))
  unique : ∃ i, y i ≠ x (next i) ∧ ∀ j, j ≠ i → y j = x (next j)

end TriangleFree.Dual
