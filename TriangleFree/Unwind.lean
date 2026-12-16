-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CycleOdd
public import TriangleFree.DualRows

@[expose] public section

/-! Expansion of a cycle with one disagreement. We prescribe the left
bit at the selected visit. The correction to the left reference bits
changes at the selected visit and at the disagreeing wire. These two
events cancel if they coincide. -/
namespace TriangleFree.CycleOdd
open Dual

variable {k : ℕ}

private def crossed (p q : Fin k) (t : ℕ) : Bool :=
  xor (decide (p.val < t)) (decide (q.val < t))

private theorem pass (p i : Fin k) :
    decide (p.val < i.val + 1) = xor (decide (p.val < i.val)) (decide (i = p)) := by
  by_cases h : i = p
  · simp [h]
  · have ne : i.val ≠ p.val := mt Fin.ext h
    simp [h, show p.val < i.val + 1 ↔ p.val < i.val by omega]

private theorem crossed_next (p q i : Fin k) :
    crossed p q (next i).val =
      xor (crossed p q i.val) (xor (decide (i = p)) (decide (i = q))) := by
  have step : crossed p q (next i).val = crossed p q (i.val + 1) := by
    unfold next
    split
    · rfl
    · rw [show i.val + 1 = k by omega]
      simp [crossed]
  rw [step, crossed, pass p i, pass q i, crossed]
  exact (by decide : ∀ a b c d : Bool,
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d)) _ _ _ _

/-- Place one change of parity at a prescribed visit and make all
successive bits agree, including at the closing wire. -/
theorem unwind_words (X Y : Word k)
    (unique : ∃ i, Y i ≠ X (next i) ∧ ∀ j, j ≠ i → Y j = X (next j))
    (p : Fin k) (b : Bool) :
    ∃ L R : Word k, L p = b ∧ (∀ i, R i = L (next i)) ∧
      ∀ i, xor (xor (X i) (Y i)) (xor (L i) (R i)) = decide (i = p) := by
  obtain ⟨q, bad, good⟩ := unique
  have endpoints (i : Fin k) : Y i = xor (X (next i)) (decide (i = q)) := by
    by_cases h : i = q
    · subst i
      rw [decide_eq_true rfl]
      exact (by decide : ∀ x y : Bool, x ≠ y → x = xor y true) _ _ bad
    · simp [h, good i h]
  let c := xor b (xor (X p) (crossed p q p.val))
  let L : Word k := fun i => xor c (xor (X i) (crossed p q i.val))
  refine ⟨L, fun i => L (next i), ?_, fun _ => rfl, ?_⟩
  · exact (by decide : ∀ a d : Bool, xor (xor a d) d = a) b _
  · intro i
    dsimp only [L]
    rw [crossed_next, endpoints i]
    exact (by decide : ∀ x y c d u v : Bool,
      xor (xor x (xor y v)) (xor (xor c (xor x d))
        (xor c (xor y (xor d (xor u v))))) = u) _ _ _ _ _ _

/-- The selected orientation and agreement on the old wires determine
the required parity changes along the trace. -/
theorem Trace.unwind {n m : ℕ} {W : Wires n m} (C : Trace W.rev k) (A : Assignment n m)
    (unique : ∃ i, A (C.right i).1 (C.right i).2 ≠
        A (W.rev (C.right i)).1 (W.rev (C.right i)).2 ∧
      ∀ j, j ≠ i → A (C.right j).1 (C.right j).2 =
        A (W.rev (C.right j)).1 (W.rev (C.right j)).2)
    (p : Fin k) (b : Bool) :
    ∃ L R : Word k, L p = b ∧ (∀ i, R i = L (next i)) ∧
      ∀ i, xor (xor (A (C.left i).1 (C.left i).2) (A (C.right i).1 (C.right i).2))
        (xor (L i) (R i)) = decide (i = p) := by
  simp only [C.wire] at unique
  exact unwind_words (fun i => A (C.left i).1 (C.left i).2)
    (fun i => A (C.right i).1 (C.right i).2) unique p b

end TriangleFree.CycleOdd
