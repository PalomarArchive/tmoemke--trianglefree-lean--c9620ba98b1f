-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalShape

@[expose] public section

/-!
A single free visit below further bonuses. Simultaneous exchange
preserves the bitwise xor of the two words. If the upper bonuses
cannot decrease in total, the positive visit price forces exchange
at precisely the other child.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

theorem gate_flex_at {m : ℕ} {S : Finset (Word m)} {F h : Word m → ℝ}
    {a : ℝ} {s : ParitySite m} {X Y : Word m}
    (ex : Exchange S F) (pos : 0 < a)
    (good : ∀ U V, (∀ j, xor (U j) (V j) = xor (X j) (Y j)) → h X + h Y ≤ h U + h V)
    (top : MaxWord S (fun U => F U + (h U + a * asScalar (s.project U s.i))) X)
    (ref : MaxWord S (fun U => F U + (h U + a * asScalar (s.project U s.i))) Y)
    (off : s.project X s.i = false) (off' : s.project Y s.i = false)
    (ne : X s.i ≠ Y s.i) :
    MaxWord S (fun U => F U + (h U + a * asScalar (s.project U s.i))) (flip X s.i s.j) := by
  obtain ⟨k,_,_,hx,hy,le⟩ := ex X top.1 Y ref.1 s.i ne
  have cmp := good (flip X s.i k) (flip Y s.i k) (by
    intro j
    simp only [flip]
    split <;> simp)
  have ux := top.2 _ hx
  have uy := ref.2 _ hy
  simp only [off,off',asScalar,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero] at ux uy
  have nonneg (U : Word m) :
      0 ≤ a * (if s.project U s.i then (1:ℝ) else 0) := by
    split <;> simp [pos.le]
  have cy := nonneg (flip Y s.i k)
  have partner : k = s.j := by
    by_contra no
    have yes : s.project (flip X s.i k) s.i = true := by
      rw [s.mark] at off ⊢
      simp only [flip,eq_self,true_or,↓reduceIte,s.distinct.symm,Ne.symm no,
        or_self]
      exact (by decide : ∀ x y z : Bool, xor x (xor y z) = false →
        xor x (xor (!y) z) = true) _ _ _ off
    rw [yes,ite_eq_left rfl,mul_one] at ux
    linarith
  subst k
  refine ⟨hx,fun Z hz => (top.2 Z hz).trans ?_⟩
  simp only [off,asScalar,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero]
  linarith [nonneg (flip X s.i s.j)]

end TriangleFree.Search.Position
