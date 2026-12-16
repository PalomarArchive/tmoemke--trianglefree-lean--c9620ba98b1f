-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualRows

@[expose] public section

/-! Detect a parity row by testing all consistent binary assignments.
The tests need not be feasible words for the local gate tables. -/
namespace TriangleFree.Dual
variable {n m : ℕ} {W : Wires n m} {r : Row n m}

def readTest (A : Assignment n m) (t : Test n m) := result t (A t.1)

def OddOn (W : Wires n m) (r : Row n m) : Prop :=
  ∀ A, Agrees W A → ∑ t ∈ r, readTest A t = 1

def pulse (W : Wires n m) (p : Port n m) : Assignment n m :=
  fun v i => decide ((v,i) = p ∨ (v,i) = W.rev p)

theorem pulse_agrees (W : Wires n m) (p : Port n m) : Agrees W (pulse W p) := by
  intro q
  have eq : W.rev q = p ↔ q = W.rev p :=
    ⟨fun h => by rw [← h, W.inv q], fun h => by rw [h, W.inv p]⟩
  simp only [pulse, Prod.mk.eta, eq, W.inv.injective.eq_iff, or_comm]

theorem vanishes {A : Assignment n m} (h : OddOn W r) (ha : Agrees W A) :
    ∑ p : Port n m, (cover r p : ZMod 2) * (if A p.1 p.2 then 1 else 0) = 0 := by
  have b : ∑ t ∈ r, bias t = 1 := by
    simpa [readTest, result, parity] using h (fun _ _ => false) (fun _ => rfl)
  have e := h A ha
  simp only [readTest, result, Finset.sum_add_distrib, b, add_eq_left] at e
  rw [← sum_tests r (fun p => (if A p.1 p.2 then 1 else 0 : ZMod 2))]
  exact e

theorem pulse_balance (h : OddOn W r) (p : Port n m) :
    (cover r p : ZMod 2) + (if W.rev p = p then 0 else (cover r (W.rev p) : ZMod 2)) = 0 := by
  have e := vanishes h (pulse_agrees W p)
  by_cases fixed : W.rev p = p
  · simpa [pulse, fixed, mul_ite] using e
  have terms (q : Port n m) : (cover r q : ZMod 2) * (if pulse W p q.1 q.2 then 1 else 0) =
      (if q = p then (cover r q : ZMod 2) else 0) +
      (if q = W.rev p then (cover r q : ZMod 2) else 0) := by
    by_cases hq : q = p
    · subst q; simp [pulse, Ne.symm fixed]
    · simp [pulse, hq, mul_ite]
  simp only [terms, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simpa [fixed] using e

theorem row_of_odd (h : OddOn W r) (simple : ∀ p, cover r p ≤ 1) : IsRow W r := by
  refine ⟨simple, ?_, ?_, ?_⟩
  · intro p
    by_cases eq : W.rev p = p
    · rw [eq]
    have bal := pulse_balance h p
    simp only [eq, ite_false] at bal
    have d := simple p
    have d' := simple (W.rev p)
    have a : cover r p = 0 ∨ cover r p = 1 := by omega
    have b : cover r (W.rev p) = 0 ∨ cover r (W.rev p) = 1 := by omega
    rcases a with a | a <;> rcases b with b | b <;> simp [a,b] at bal ⊢
  · intro p eq
    have bal := pulse_balance h p
    have d := simple p
    by_contra g
    have one : cover r p = 1 := by omega
    simp [eq,one] at bal
  · simpa [readTest, result, parity] using h (fun _ _ => false) (fun _ => rfl)

theorem odd_iff_row (simple : ∀ p, cover r p ≤ 1) : OddOn W r ↔ IsRow W r :=
  ⟨fun h => row_of_odd h simple, fun h _ ha => row_odd h ha⟩

end TriangleFree.Dual
