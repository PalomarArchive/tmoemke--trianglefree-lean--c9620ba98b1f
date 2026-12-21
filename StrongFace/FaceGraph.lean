-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBase
public import Solution

/-!
# The polynomial bit machine as an integer optimization oracle

Both tasks use the same machine and the public input and output encodings.
Only the factor task can fail. A zero-price request detects this case before
the reduction is invoked. One final call at the returned objective gives
the full answer in the original bit format.
-/

@[expose] public section
namespace StrongFace.Graph
open TriangleFreePublication

variable {n m : ℕ}

def encode (X : Word m) : Z m := fun i => if X i then 1 else 0

def output (mode : Bool) (X : Word m) : List Bool :=
  if mode then true :: List.ofFn X else List.ofFn X

def read (mode : Bool) (bits : List Bool) : Word m :=
  fun i => (if mode then bits.tail else bits).getD i.val false

theorem read_output (mode : Bool) (X : Word m) : read mode (output mode X) = X := by
  funext i
  cases mode <;> simp [read, output]

def prices (p : Z m) : Vec m := fun i => (p i : ℚ)

theorem value_prices (p : Z m) (X : Word m) :
    value (prices p) X = ((p ⬝ᵥ encode X : ℤ) : ℚ) := by
  simp [value, prices, dotProduct, encode, bit, apply_ite (fun x : ℤ => (x : ℚ))]

theorem val_encode (w : R m) (X : Word m) :
    val w (encode X) = realValue w X := by
  simp [val, encode, realValue, bit, apply_ite (fun x : ℤ => (x : ℝ)),
    apply_ite (fun x : ℚ => (x : ℝ))]

variable (edge : Fin m → Fin n × Fin n)

def legal (mode : Bool) (X : Word m) : Prop :=
  if mode then factorFeasible edge X else feasible edge X

def family (mode : Bool) : Set (Z m) :=
  {x | ∃ X, legal edge mode X ∧ encode X = x}

theorem binary (mode : Bool) : Binary (family edge mode) := by
  rintro _ ⟨X,_,rfl⟩ _ ⟨Y,_,rfl⟩ i
  simp only [Pi.sub_apply, encode]
  cases X i <;> cases Y i <;> decide

theorem opt_iff (mode : Bool) (w : R m) (X : Word m) (hx : legal edge mode X) :
    encode X ∈ opt (family edge mode) w ↔
      ∀ Y, legal edge mode Y → realValue w Y ≤ realValue w X := by
  constructor
  · intro h Y hy
    simpa only [val_encode] using h.2 (encode Y) ⟨Y,hy,rfl⟩
  · intro h
    refine ⟨⟨X,hx,rfl⟩,?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    simpa only [val_encode] using h Y hy

def request (mode : Bool) (p : Z m) : List Bool :=
  mode :: MachineInput.graph edge (prices p)

def call (mode : Bool) (p : Z m) : List Bool :=
  BitMatch.machine 462 (request edge mode p)

def oracle (mode : Bool) (p : Z m) : Z m :=
  encode (read mode (call edge mode p))

variable (ordered : ∀ i, (edge i).1 < (edge i).2) (simple : Function.Injective edge)
include ordered simple

theorem call_spec (mode : Bool) (p : Z m) :
    (∃ X, call edge mode p = output mode X ∧ legal edge mode X ∧
      ∀ Y, legal edge mode Y → value (prices p) Y ≤ value (prices p) X) ∨
    (mode = true ∧ call edge mode p = [false] ∧ ¬ ∃ X, legal edge mode X) := by
  let G : TriangleFree.Graph n m := ⟨edge,ordered,simple⟩
  obtain ⟨matching,factor⟩ := BitMatch.machine_spec 462 le_rfl G (prices p)
  cases mode
  · exact Or.inl matching
  · rcases factor with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl,h⟩

/-- An empty output list in matching mode, or a zero incidence bit for a
one-edge matching, must never be treated as factor infeasibility. -/
theorem zero_failure_iff (mode : Bool) :
    (mode = true ∧ call edge mode 0 = [false]) ↔ ¬ ∃ X, legal edge mode X := by
  rcases call_spec edge ordered simple mode 0 with ⟨X,h,hx,_⟩ | ⟨ht,hf,hn⟩
  · constructor
    · rintro ⟨rfl,hf⟩
      simp [h, output] at hf
    · intro hn
      exact False.elim (hn ⟨X,hx⟩)
  · exact ⟨fun _ => hn, fun _ => ⟨ht,hf⟩⟩

theorem oracle_correct (mode : Bool) (hne : ∃ X, legal edge mode X) :
    Correct (family edge mode) (oracle edge mode) := by
  intro p
  rcases call_spec edge ordered simple mode p with ⟨X,h,hx,best⟩ | ⟨_,_,hn⟩
  · rw [oracle, h, read_output]
    refine ⟨⟨X,hx,rfl⟩,?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    have hc := best Y hy
    rw [value_prices, value_prices] at hc
    exact_mod_cast hc
  · exact False.elim (hn hne)

variable (solve : (Z m → Z m) → R m → Z m)
variable (hs : ∀ S O u, Binary S → Correct S O → face S (solve O u) = opt S u)

/-- In factor mode test existence before invoking the optimizer. On a
nonempty family there is a single final call at the exposing objective. -/
def answer (mode : Bool) (w : R m) : List Bool :=
  if mode = true ∧ call edge mode 0 = [false] then [false]
  else call edge mode (solve (oracle edge mode) w)

include hs

/-- All ties are preserved among maximizers, even if the oracle selects
different maximizers for different integer prices. -/
theorem whole_face (mode : Bool) (w : R m) (hne : ∃ X, legal edge mode X) :
    face (family edge mode) (solve (oracle edge mode) w) = opt (family edge mode) w :=
  hs _ _ w (binary edge mode) (oracle_correct edge ordered simple mode hne)

theorem answer_spec (mode : Bool) (w : R m) :
    (∃ X, answer edge solve mode w = output mode X ∧ legal edge mode X ∧
      ∀ Y, legal edge mode Y → realValue w Y ≤ realValue w X) ∨
    (mode = true ∧ answer edge solve mode w = [false] ∧ ¬ ∃ X, legal edge mode X) := by
  by_cases hne : ∃ X, legal edge mode X
  · have htest := mt (zero_failure_iff edge ordered simple mode).mp (not_not.mpr hne)
    let p := solve (oracle edge mode) w
    have hmem : oracle edge mode p ∈ opt (family edge mode) w := by
      rw [← whole_face edge ordered simple solve hs mode w hne]
      exact oracle_correct edge ordered simple mode hne p
    rcases call_spec edge ordered simple mode p with ⟨X,h,hx,_⟩ | ⟨_,_,hn⟩
    · rw [oracle, h, read_output] at hmem
      exact Or.inl ⟨X, by rw [answer, ite_eq_right htest]; exact h, hx,
        (opt_iff edge mode w X hx).mp hmem⟩
    · exact False.elim (hn hne)
  · have htest := (zero_failure_iff edge ordered simple mode).mpr hne
    exact Or.inr ⟨htest.1, by rw [answer, ite_eq_left htest], hne⟩

/-- Both output formats and correctness conditions of the public
optimization theorem, now with the real weight vector passed to the
reduction. Only integer prices reach the bit machine. -/
theorem answer_both (w : R m) :
    (∃ X, answer edge solve false w = List.ofFn X ∧ feasible edge X ∧
      ∀ Y, feasible edge Y → realValue w Y ≤ realValue w X) ∧
    ((∃ X, answer edge solve true w = true :: List.ofFn X ∧ factorFeasible edge X ∧
      ∀ Y, factorFeasible edge Y → realValue w Y ≤ realValue w X) ∨
     (answer edge solve true w = [false] ∧ ¬ ∃ X, factorFeasible edge X)) := by
  constructor
  · simpa only [output, legal, Bool.false_eq_true, ite_false, false_and, or_false] using
      answer_spec edge ordered simple solve hs false w
  · simpa only [output, legal, ite_true, true_and] using
      answer_spec edge ordered simple solve hs true w

omit ordered simple hs

/-- The price bit budget includes one denominator bit even for integer
prices and one sign bit per edge. -/
theorem price_bits {d : ℕ} {p : Z m} (hp : Bdd p (2^d)) :
    weightBits (prices p) ≤ m * (d+3) := by
  have hnum (i : Fin m) : (p i).natAbs.log2 + 1 ≤ d+1 := by
    by_cases hz : (p i).natAbs = 0
    · simp [hz]
    have habs : (p i).natAbs ≤ 2^d := Int.ofNat_le.mp (by
      rw [Int.natCast_natAbs, Int.natCast_pow]
      exact hp i)
    exact (Nat.log2_lt hz).mpr (habs.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))
  have hsum : (∑ i, ((p i).natAbs.log2 + 1)) ≤ m * (d+1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hnum i))
  simp only [weightBits, prices, Rat.num_intCast, Rat.den_intCast,
    show (1 : ℕ).log2 = 0 by decide, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, zero_add, mul_one]
  rw [Nat.mul_add] at hsum ⊢
  omega

/-- A single finite bit machine supports every integer price query on
both graph families, with time and space polynomial in graph size and
the bit budget per coordinate. -/
theorem call_time :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      (∀ bits, tm.ComputesTidilyInTimeAndSpace bits (BitMatch.machine 462 bits)
        (C * (bits.length + 1)^D) (C * (bits.length + 1)^D)) ∧
      ∀ {n m : ℕ} (e : Fin m → Fin n × Fin n),
        (∀ i, (e i).1 < (e i).2) → Function.Injective e →
        ∀ (mode : Bool) (d : ℕ) (p : Z m), Bdd p (2^d) →
          let L := n + m + m * (d+3) + 1
          (request e mode p).length ≤ 3 * L^2 ∧
          tm.ComputesTidilyInTimeAndSpace (request e mode p) (call e mode p)
            (C * L^D) (C * L^D) := by
  obtain ⟨k,C,D,Q,hQ,tm,raw,run⟩ := BitMatch.Outer.tidy_input (BitMatch.machine_time 462)
  refine ⟨k,C,D,Q,hQ,tm,raw,?_⟩
  intro n m e ho hi mode d p hp
  let G : TriangleFree.Graph n m := ⟨e,ho,hi⟩
  have hb : n + m + weightBits (prices p) + 1 ≤ n + m + m * (d+3) + 1 := by
    have := price_bits hp
    omega
  have hc := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb D)
  refine ⟨?_,(run G (prices p) mode).mono hc hc⟩
  exact (BitMatch.Outer.input_length_le G (prices p) mode).trans
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hb 2))

end StrongFace.Graph
