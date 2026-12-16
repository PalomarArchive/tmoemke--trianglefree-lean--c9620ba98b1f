-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Propagation

@[expose] public section

/-! The cycle assertion of the pseudoforest lemma. A disagreement reverses
the sign of the next coefficient. With an even number of disagreements this
rule closes the cycle, producing a balanced variation with odd entries. -/

namespace TriangleFree.CycleOdd
open Search
variable {k : ℕ}

/-- The right port at i is joined to the left port at the next visit. -/
def next (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

theorem next_surjective (k : ℕ) : Function.Surjective (next (k := k)) := by
  intro i
  by_cases h : i.val = 0
  · refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩
    simp only [next, show ¬k - 1 + 1 < k by omega, dite_false, h]
  · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
    simp only [next, show i.val - 1 + 1 < k by omega, dite_true]
    omega

/-- At a visit, each of the two bits is changed from its reference value. -/
def sgn (x : Bool) : ℤ := if x then -1 else 1

theorem odd_sgn (x : Bool) : Odd (sgn x) := by
  cases x
  · exact ⟨0, by decide⟩
  · exact ⟨-1, by decide⟩

def disagreements (L R : Word k) : ℕ :=
  (Finset.univ.filter fun i => R i ≠ L (next i)).card

def before (L R : Word k) (p : ℕ) : ℕ :=
  ∑ i : Fin k, if i.val < p then (if R i ≠ L (next i) then 1 else 0) else 0

theorem before_step (L R : Word k) (i : Fin k) :
    before L R (i.val + 1) = before L R i.val + (if R i ≠ L (next i) then 1 else 0) := by
  have split (j : Fin k) :
      (if j.val < i.val + 1 then (if R j ≠ L (next j) then 1 else 0) else 0 : ℕ) =
      (if j.val < i.val then (if R j ≠ L (next j) then 1 else 0) else 0) +
      (if j = i then (if R i ≠ L (next i) then 1 else 0) else 0) := by
    by_cases h : j = i
    · simp [h]
    · have h' : j.val ≠ i.val := mt Fin.ext h
      simp [show j.val < i.val + 1 ↔ j.val < i.val by omega, h]
  simp only [before, split, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem before_end (L R : Word k) : before L R k = disagreements L R := by
  simp only [before, Fin.isLt, ite_true, disagreements, Finset.card_filter]

/-- At every wire the two signed changes agree, including at the closing wire. -/
theorem signed_turns (L R : Word k) (he : Even (disagreements L R)) :
    ∃ z : Fin k → ℤ, (∀ i, z i = 1 ∨ z i = -1) ∧
      ∀ i, z i * sgn (R i) = z (next i) * sgn (L (next i)) := by
  let z : Fin k → ℤ := fun i => (-1) ^ before L R i.val
  refine ⟨z, fun i => neg_one_pow_eq_or ℤ _, ?_⟩
  intro i
  have step : z (next i) = (-1) ^ before L R (i.val + 1) := by
    unfold z next
    split
    · rfl
    · rw [show i.val + 1 = k by omega, before_end, he.neg_one_pow]
      simp [before]
  rw [step, before_step, pow_add]
  cases R i <;> cases L (next i) <;> simp [sgn, z]

theorem odd_product {x : ℤ} (h : x = 1 ∨ x = -1) (b : Bool) :
    Odd (x * sgn b) := by
  rcases h with rfl | rfl
  · simpa using odd_sgn b
  · simpa using (odd_sgn b).neg


variable {P : Type*} {mate : P → P}

/-- Visits use different ports. Several visits may be at the same underlying
gate, and a cycle of two parallel wires is allowed. -/
structure Trace (mate : P → P) (k : ℕ) where
  left : Fin k → P
  right : Fin k → P
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  separate : ∀ i j, left i ≠ right j
  wire : ∀ i, mate (right i) = left (next i)

namespace Trace
variable (C : Trace mate k) [DecidableEq P]

def combination (s : P → ℤ) (z : Fin k → ℤ) : P → ℤ :=
  ∑ i, z i • (s (C.left i) • unit (C.left i) + s (C.right i) • unit (C.right i))

theorem generated {R : P → P → Prop} (ht : ∀ i, R (C.left i) (C.right i))
    (s : P → ℤ) (z : Fin k → ℤ) :
    Variation R s (C.combination s z) :=
  Finset.sum_induction _ (Variation R s) (fun _ _ => Variation.add)
    Variation.zero (fun i _ => Variation.scale _ (.turn (ht i)))

theorem at_left (s : P → ℤ) (z : Fin k → ℤ) (i : Fin k) :
    C.combination s z (C.left i) = z i * s (C.left i) := by
  rw [combination, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unit, C.separate]
  · intro j _ hji
    simp [unit, C.separate, C.left_inj.eq_iff, Ne.symm hji]

theorem at_right (s : P → ℤ) (z : Fin k → ℤ) (i : Fin k) :
    C.combination s z (C.right i) = z i * s (C.right i) := by
  rw [combination, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unit, Ne.symm (C.separate i i)]
  · intro j _ hji
    simp [unit, Ne.symm (C.separate j i), C.right_inj.eq_iff, Ne.symm hji]

theorem outside (s : P → ℤ) (z : Fin k → ℤ) {p : P}
    (hl : ∀ i, p ≠ C.left i) (hr : ∀ i, p ≠ C.right i) :
    C.combination s z p = 0 := by
  rw [combination, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [unit, hl, hr]

theorem balanced (inv : Function.Involutive mate)
    {s : P → ℤ} {z : Fin k → ℤ}
    (eq : ∀ i, z i * s (C.right i) = z (next i) * s (C.left (next i))) :
    ∀ p, C.combination s z p = C.combination s z (mate p) := by
  have hr (i : Fin k) :
      C.combination s z (C.right i) = C.combination s z (mate (C.right i)) := by
    rw [C.wire, C.at_right, C.at_left, eq i]
  intro p
  by_cases right : ∃ i, p = C.right i
  · obtain ⟨i, rfl⟩ := right
    exact hr i
  by_cases other : ∃ i, mate p = C.right i
  · obtain ⟨i, hi⟩ := other
    have h := hr i
    rw [← hi, inv p] at h
    exact h.symm
  push Not at right other
  have free (q : P) (h : ∀ i, mate q ≠ C.right i) (i : Fin k) : q ≠ C.left i := by
    obtain ⟨j, rfl⟩ := next_surjective k i
    intro e
    apply h j
    rw [e, ← C.wire, inv]
  rw [C.outside s z (free p other) right,
    C.outside s z (free (mate p) (by rwa [inv p])) other]


/-- With even disagreement count, all cycle ports, and only those, get
nonzero changes. Every cycle change is odd. The coefficients are integers. -/
theorem balanced_odd_variation (inv : Function.Involutive mate)
    {R : P → P → Prop} (ht : ∀ i, R (C.left i) (C.right i))
    {s : P → ℤ} {L Rf : Word k}
    (hl : ∀ i, s (C.left i) = sgn (L i))
    (hr : ∀ i, s (C.right i) = sgn (Rf i))
    (he : Even (disagreements L Rf)) :
    ∃ x, Variation R s x ∧ (∀ p, x p = x (mate p)) ∧
      (∀ i, Odd (x (C.left i)) ∧ Odd (x (C.right i))) ∧
      ∀ p, (∀ i, p ≠ C.left i) → (∀ i, p ≠ C.right i) → x p = 0 := by
  obtain ⟨z, hz, eq⟩ := signed_turns L Rf he
  refine ⟨_, C.generated ht s z, C.balanced inv ?_, ?_, fun _ => C.outside s z⟩
  · intro i
    rw [hr i, hl (next i)]
    exact eq i
  · intro i
    rw [C.at_left, C.at_right, hl i, hr i]
    exact ⟨odd_product (hz i) _, odd_product (hz i) _⟩

/-- The second assertion of the pseudoforest lemma. Each cycle visit must
be an actual tight turn, not just a connection in the turn graph. -/
theorem odd (hk : 0 < k) (inv : Function.Involutive mate)
    {R : P → P → Prop} {s : P → ℤ} (generic : Generic R s mate)
    (ht : ∀ i, R (C.left i) (C.right i)) {L Rf : Word k}
    (hl : ∀ i, s (C.left i) = sgn (L i)) (hr : ∀ i, s (C.right i) = sgn (Rf i)) :
    Odd (disagreements L Rf) := by
  by_contra hn
  obtain ⟨x, gen, bal, odd, _⟩ := C.balanced_odd_variation inv ht hl hr
    (Nat.not_odd_iff_even.mp hn)
  exact generic x gen bal _ (odd ⟨0,hk⟩).1

/-- In particular, with port reference bits the disagreement test reads
the two ends of each wire in the trace and compares their bits. -/
theorem odd_wire_count (hk : 0 < k) (inv : Function.Involutive mate)
    {R : P → P → Prop} (ref : P → Bool)
    (generic : Generic R (fun p => sgn (ref p)) mate)
    (ht : ∀ i, R (C.left i) (C.right i)) :
    Odd (Finset.univ.filter fun i => ref (C.right i) ≠ ref (mate (C.right i))).card := by
  have h := C.odd hk inv generic ht (L := fun i => ref (C.left i))
    (Rf := fun i => ref (C.right i)) (fun _ => rfl) (fun _ => rfl)
  simpa only [disagreements, C.wire] using h

end Trace
end TriangleFree.CycleOdd
