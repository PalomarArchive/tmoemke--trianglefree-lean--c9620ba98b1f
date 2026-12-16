-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Layout
public import TriangleFree.Link

@[expose] public section

/-!
The variation invariant for real gates. Use all feasible words,
including words which do not maximize at the current prices. This
allows the invariant to survive later changes of prices.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ}

def change (X Y : Assignment n m) (p : Port n m) : ℤ :=
  (if X p.1 p.2 then 1 else 0) - (if Y p.1 p.2 then 1 else 0)

def accepts (S : Domain n m) (X : Assignment n m) := ∀ v, X v ∈ S v

inductive Changes (S : Domain n m) (G : Table n m ℝ) :
    (Port n m → ℤ) → ℝ → Prop
  | zero : Changes S G 0 0
  | pair (X Y : Assignment n m) (hx : accepts S X) (hy : accepts S Y) :
      Changes S G (change X Y) (eval X G - eval Y G)
  | add {x y a b} : Changes S G x a → Changes S G y b → Changes S G (x + y) (a + b)
  | scale {x a} (k : ℤ) : Changes S G x a → Changes S G (k • x) (k • a)

namespace Layout

def Regular (L : Layout (Port n m)) (S : Domain n m) (G : Table n m ℝ) :=
  ∀ x, Changes S G x 0 → L.Balanced x → ∀ p, Even (x p)

end Layout
end TriangleFree.Search
