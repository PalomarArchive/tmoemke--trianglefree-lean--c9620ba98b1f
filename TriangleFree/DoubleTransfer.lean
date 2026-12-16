-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleUnique
public import TriangleFree.HeightStack

@[expose] public section

/-!
For any local price vector the total price distinguishes the top
words on a fixed ordinary input. In particular a tight turn cannot
move a mark to another one with the same fee, even across centers.
-/
namespace TriangleFree.Search.Position.Stacked
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {v : Fin n} {U V : Word m} {i j : Fin m}
    {q : Prices ℝ m}

theorem local_injective (stack : X.Stacked)
    (hu : MaxWord (X.S v) (adjust (X.G v) q) U)
    (hv : MaxWord (X.S v) (adjust (X.G v) q) V)
    (fixed : ∀ l, X.L.wire (v,l) ≠ (v,l) → U l = V l)
    (pay_eq : pay q U = pay q V) : U = V := by
  have eq := le_antisymm (hv.2 U hu.1) (hu.2 V hv.1)
  simp only [adjust,pay_eq,add_left_inj] at eq
  exact stack.freeRegular.local_unique (A := X.A) (fun w => (X.now.peak w).1)
    hu.1 hv.1 eq fixed (fun _ hg he => (he hg).elim)

theorem no_neutral_turn (stack : X.Stacked)
    (hi : X.L.marked (v,i)) (hj : X.L.marked (v,j))
    (top : MaxWord (X.S v) (adjust (X.G v) q) U)
    (turn : Turn (X.S v) (adjust (X.G v) q) U i j) :
    rate q U i + rate q U j ≠ 0 := by
  intro cancel
  have tie := value_flip q U turn.1
  rw [cancel,sub_eq_zero] at tie
  have eq : flip U i j = U := by
    refine stack.local_injective turn.2 top ?_ tie
    intro l hl
    have a : l ≠ i := fun e => hl (e.symm ▸ X.L.marked_fixed hi)
    have b : l ≠ j := fun e => hl (e.symm ▸ X.L.marked_fixed hj)
    simp [flip,a,b]
  simpa [flip] using congrFun eq i

theorem no_transfer (stack : X.Stacked)
    (hi : X.L.marked (v,i)) (hj : X.L.marked (v,j))
    (same : X.p (v,i) = X.p (v,j))
    (top : MaxWord (X.S v) (X.current v) U)
    (off : U i = false) (on : U j = true)
    (turn : Turn (X.S v) (X.current v) U i j) : False := by
  refine stack.no_neutral_turn (q := fun l => X.p (v,l)) hi hj top turn ?_
  simp [rate,directionSign,off,on,same]

end TriangleFree.Search.Position.Stacked
