-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Rectify

@[expose] public section

/-!
Relax the new center equation. An even total suffices for integral
correction by the certified turns. Applying this to a double gives
a test on the original, undoubled total.
-/
namespace TriangleFree.CycleOdd.Trace
open Restore

variable {P : Type*} {mate : P → P} {k : ℕ} (C : Trace mate k) (b : P → Bool)

private theorem centered_parities {M : Fin k → ℤ} (total : Even (∑ i, M i)) :
    ∃ N : Fin k → ℤ, ∑ i, N i = 0 ∧ ∀ i, Even (M i - N i) := by
  by_cases pos : 0 < k
  · let j : Fin k := ⟨0,pos⟩
    refine ⟨fun i => M i - if i = j then ∑ l, M l else 0,?_,?_⟩
    · simp [Finset.sum_sub_distrib]
    intro i
    rw [sub_sub_cancel]
    split
    · exact total
    exact Even.zero
  have empty : IsEmpty (Fin k) := ⟨fun i => pos (Nat.zero_lt_of_lt i.isLt)⟩
  exact ⟨0,by simp,fun i => isEmptyElim i⟩

theorem double_defect {x : P → ℤ} {M : Fin k → ℤ}
    (parity : ∀ i, Even (x (C.left i) - x (C.right i) - M i))
    (four : ∃ d : ℤ,
      (∑ i, (sgn (b (C.left i)) * (x+x) (C.left i) -
        sgn (b (C.right i)) * (x+x) (C.right i))) = 4 * d) :
    Even (∑ i, M i) := by
  let d (i : Fin k) := sgn (b (C.left i)) * x (C.left i) - sgn (b (C.right i)) * x (C.right i)
  have each (i) : Even (d i - M i) := by
    have e := parity i
    rw [Int.even_iff] at e ⊢
    unfold d
    cases b (C.left i) <;> cases b (C.right i) <;> simp [sgn] <;> omega
  choose h eq using each
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at sum
  obtain ⟨a,ha⟩ := four
  simp only [Pi.add_apply,mul_add,add_sub_add_comm,Finset.sum_add_distrib] at ha
  change (∑ i, d i) + (∑ i, d i) = 4 * a at ha
  exact ⟨a - ∑ i, h i,by omega⟩

variable [DecidableEq P]

theorem rectify_even (inv : Function.Involutive mate)
    (last : ∀ i, b (C.right i) ≠ b (mate (C.right i)) ↔ i.val + 1 = k)
    (x : P → ℤ) (M : Fin k → ℤ) (vary : (P → ℤ) → Prop)
    (add : ∀ u v, vary u → vary v → vary (u+v))
    (scale : ∀ (c : ℤ) u, vary u → vary (c • u))
    (zero : vary 0) (piv : ∀ i, vary (C.pivot b i))
    (off : ∀ p, (∀ i, p ≠ C.left i ∧ p ≠ C.right i) → x p = x (mate p))
    (parity : ∀ i, Even (x (C.left i) - x (C.right i) - M i)) (total : Even (∑ i, M i)) :
    ∃ z, vary (z-x) ∧ (∀ p, z p = z (mate p)) ∧
      (∀ p, (∀ i, p ≠ C.left i ∧ p ≠ C.right i) → z p = x p) ∧
      (∀ i, Even (z (C.left i) - z (C.right i) - M i)) ∧
      ((∀ p, Even (z p)) → ∃ d : ℤ,
        (∑ i, (sgn (b (C.left i)) * x (C.left i) - sgn (b (C.right i)) * x (C.right i))) =
          4 * d) := by
  obtain ⟨N,zeroN,evenN⟩ := centered_parities total
  have pn (i) : Even (x (C.left i) - x (C.right i) - N i) := by
    simpa only [sub_add_sub_cancel] using (parity i).add (evenN i)
  obtain ⟨z,corr,bal,ext,e,four⟩ := C.rectify_signed b inv last x N vary add scale zero piv off pn zeroN
  refine ⟨z,corr,bal,ext,fun i => ?_,four⟩
  have h := (e i).sub (evenN i)
  rw [Int.even_iff] at h ⊢
  omega

end TriangleFree.CycleOdd.Trace
