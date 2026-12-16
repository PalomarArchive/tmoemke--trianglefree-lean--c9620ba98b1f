-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.BigOperators.Fin
public import TriangleFree.Gap

@[expose] public section

/-! Finite sums with positive, successively halved coefficients
distinguish all binary words of a fixed length. -/
namespace TriangleFree

def score {k : ℕ} (g : ℕ → ℚ) (f : Word k) := ∑ i : Fin k, bit (f i) * g i

theorem score_cons {k : ℕ} (g : ℕ → ℚ) (f : Word (k+1)) :
    score g f = bit (f 0) * g 0 + score (fun j => g (j+1)) (fun i : Fin k => f i.succ) := by
  exact Fin.sum_univ_succ _

theorem score_unique (k : ℕ) (g : ℕ → ℚ)
    (hp : ∀ i ≤ k, 0 < g i) (hh : ∀ i, 2 * g (i+1) ≤ g i) :
    Function.Injective (@score k g) ∧ ∀ f : Word k, 0 ≤ score g f ∧ score g f < 2 * g 0 := by
  induction k generalizing g with
  | zero =>
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => by simp [score, hp 0 le_rfl]⟩
  | succ k ih =>
    let g' := fun i => g (i+1)
    let tail := fun (f : Word (k+1)) (i : Fin k) => f i.succ
    obtain ⟨unique, small⟩ := ih g' (fun i hi => hp _ (Nat.succ_le_succ hi)) (fun i => hh (i+1))
    have range (f : Word (k+1)) : 0 ≤ score g' (tail f) ∧ score g' (tail f) < g 0 :=
      ⟨(small _).1, (small _).2.trans_le (hh 0)⟩
    have parts (f : Word (k+1)) : score g f = bit (f 0) * g 0 + score g' (tail f) :=
      score_cons _ _
    constructor
    · intro a b eq
      rw [parts, parts] at eq
      have same : a 0 = b 0 := by
        cases ea : a 0 <;> cases eb : b 0 <;> try rfl
        all_goals
          simp [ea, eb, bit] at eq
          linarith [(range a).1, (range a).2, (range b).1, (range b).2]
      rw [same] at eq
      have he := unique (show score g' (tail a) = score g' (tail b) from add_left_cancel eq)
      funext i
      exact Fin.cases same (fun j => congrFun he j) i
    · intro f
      rw [parts]
      have h := range f
      cases f 0 <;> simp only [bit, ite_true, Bool.false_eq_true, ite_false, zero_mul, one_mul]
      all_goals constructor <;> linarith [hp 0 (Nat.zero_le _)]

theorem pow_four (m : ℕ) (hm : 0 < m) : 2*m^2 + 1 < 4^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m; norm_num
    have h := ih (by omega)
    rw [pow_succ 4]
    nlinarith [show 1 ≤ m by omega, Nat.mul_le_mul_left m (show 1 ≤ m by omega)]

end TriangleFree
