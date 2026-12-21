-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.QueryMatrix

@[expose] public section

/-! Conditional gains carry their own probability mass. This avoids
division on zero transcripts and keeps the convex weights explicit. -/
namespace TriangleFree.Query

open Finset
variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
  {k m : ℕ} (P : Law V A k) (D : Spec V A m) (M : Word m)

namespace Law

theorem positive_answer {s : Finset (V × A)} (hs : s.card < k) (pos : 0 < P.mass s) (v : V) :
    ∃ a, 0 < P.mass (insert (v,a) s) := by
  by_contra! h
  apply pos.not_ge
  rw [← P.step s hs v]
  exact sum_nonpos (fun a _ => h a)

theorem coherent_positive {s : Finset (V × A)} (hs : s.card ≤ k) (pos : 0 < P.mass s) :
    Coherent s := by
  intro v a b ha hb
  by_contra ne
  exact pos.ne' (P.conflict s hs v a b ha hb ne)

def conditional (s : Finset (V × A)) : Vec m :=
  fun i => ∑ a, (bit (D.pick i a) - bit (M i)) * P.mass (insert (D.read i,a) s)

theorem conditional_empty : P.conditional D M ∅ = gain D M P.mass := by
  rfl

theorem conditional_step {s : Finset (V × A)} (hs : s.card + 1 < k) (v : V) :
    (∑ a, P.conditional D M (insert (v,a) s)) = P.conditional D M s := by
  funext i
  simp only [conditional, Finset.sum_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have lt : (insert (D.read i,b) s).card < k := (card_insert_le _ _).trans_lt hs
  rw [← mul_sum, ← P.step _ lt v]
  exact congrArg (_ * ·) (sum_congr rfl fun a _ => congrArg P.mass (insert_comm _ _ _))

theorem conditional_forced {s : Finset (V × A)} (hs : s.card < k)
    {N : Word m} (forced : 0 < P.mass s →
      ∀ i a, 0 < P.mass (insert (D.read i,a) s) → D.pick i a = N i) :
    P.conditional D M s = P.mass s • diff M N := by
  funext i
  simp only [conditional, Pi.smul_apply, smul_eq_mul, diff]
  rw [mul_comm (P.mass s), ← P.step s hs (D.read i), mul_sum]
  apply sum_congr rfl
  intro a _
  have nonneg (b : A) (_ : b ∈ univ) : 0 ≤ P.mass (insert (D.read i,b) s) :=
    P.nonneg _ ((card_insert_le _ _).trans hs)
  rcases (nonneg a (mem_univ _)).eq_or_lt with hz | pos
  · rw [← hz, mul_zero, mul_zero]
  · have parent : 0 < P.mass s := by
      rw [← P.step s hs (D.read i)]
      exact pos.trans_le (single_le_sum (f := fun b => P.mass (insert (D.read i,b) s))
        nonneg (mem_univ a))
    rw [forced parent i a pos]

end Law
end TriangleFree.Query
