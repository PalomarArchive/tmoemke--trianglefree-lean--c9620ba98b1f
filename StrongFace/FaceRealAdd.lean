-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceSign
public import Mathlib.Data.Nat.Size

/-!
# Exact sign queries with two working registers

The first register is a running sum. The second forms one absolute
integer multiple by binary doubling and addition. Each instruction
costs one step, including clearing the second register. A final sign
test costs one more step. No test on the real input is needed while
constructing the program or while executing its arithmetic part.

Executing the same instructions on unit vectors tracks both registers
as integer linear forms. The coefficient bound holds at every prefix.
-/

@[expose] public section
namespace StrongFace

variable {m : ℕ}

namespace AddMachine

/-- Instruction set over the real input. -/
inductive Op (m : ℕ) where
  | clear
  | twice
  | readAdd (i : Fin m)
  | plus
  | minus

variable {A : Type} [AddCommGroup A]

def step (w : Fin m → A) (s : A × A) : Op m → A × A
  | .clear => (s.1, 0)
  | .twice => (s.1, s.2 + s.2)
  | .readAdd i => (s.1, s.2 + w i)
  | .plus => (s.1 + s.2, s.2)
  | .minus => (s.1 - s.2, s.2)

def exec (w : Fin m → A) (s : A × A) (p : List (Op m)) : A × A :=
  p.foldl (step w) s

theorem exec_append (w : Fin m → A) (s : A × A) (p q : List (Op m)) :
    exec w s (p ++ q) = exec w (exec w s p) q := List.foldl_append

/-- Nat.bits returns the least significant bit first, so process the
tail before the head. -/
def digits (i : Fin m) : List Bool → List (Op m)
  | [] => [.clear]
  | b :: bs => digits i bs ++ (if b then [.twice, .readAdd i] else [.twice])

def piece (i : Fin m) (z : ℤ) : List (Op m) :=
  digits i z.natAbs.bits ++ [if z < 0 then .minus else .plus]

def assemble (z : Z m) : List (Fin m) → List (Op m)
  | [] => []
  | i :: is => assemble z is ++ piece i (z i)

def program (z : Z m) : List (Op m) := assemble z (List.finRange m)

def column (i : Fin m) (a : ℤ) : Z m := fun j => if j = i then a else 0

def basis (i : Fin m) : Z m := column i 1

def bounded (B : ℤ) (s : Z m × Z m) : Prop := Bdd s.1 B ∧ Bdd s.2 B

/-- Every intermediate coefficient, including both endpoints. -/
def Trace (B : ℤ) (s : Z m × Z m) : List (Op m) → Prop
  | [] => bounded B s
  | op :: p => bounded B s ∧ Trace B (step basis s op) p

variable {B : ℤ} {s : Z m × Z m} {p q : List (Op m)}

theorem Trace.append (hp : Trace B s p) (hq : Trace B (exec basis s p) q) :
    Trace B s (p ++ q) := by
  induction p generalizing s with
  | nil => exact hq
  | cons op p ih =>
    rw [Trace] at hp
    rw [List.cons_append, Trace]
    exact ⟨hp.1, ih hp.2 hq⟩

theorem Trace.prefix (h : Trace B s (p ++ q)) : bounded B (exec basis s p) := by
  induction p generalizing s with
  | nil =>
    cases q with
    | nil => exact h
    | cons => exact h.1
  | cons op p ih =>
    rw [List.cons_append, Trace] at h
    exact ih h.2

theorem Trace.last (h : Trace B s p) : bounded B (exec basis s p) := by
  apply Trace.prefix (q := [])
  simpa using h

private theorem column_bound {i : Fin m} {a : ℤ} (ha : |a| ≤ B) :
    Bdd (column i a) B := by
  intro j
  rw [column]
  split
  · exact ha
  · simpa using (abs_nonneg _).trans ha

private theorem column_add (i : Fin m) (a b : ℤ) :
    column i a + column i b = column i (a+b) := by
  funext j
  simp only [Pi.add_apply, column]
  split <;> simp

theorem digits_spec (i : Fin m) (n : ℕ) (s : Z m × Z m) :
    exec basis s (digits i n.bits) = (s.1, column i (n : ℤ)) := by
  induction n using Nat.binaryRec' with
  | zero =>
    simp [exec, digits, step]
    funext j
    simp [column]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, digits, exec_append, ih]
    cases b <;> simp [exec, step, basis, column_add, Nat.bit_val, two_mul]

theorem digits_trace (i : Fin m) (n : ℕ) (hs : bounded B s)
    (hn : (n : ℤ) ≤ B) : Trace B s (digits i n.bits) := by
  induction n using Nat.binaryRec' with
  | zero =>
    rw [Nat.zero_bits, digits, Trace, Trace, step]
    exact ⟨hs, hs.1, fun _ => by simpa using hn⟩
  | bit b n hbit ih =>
    rw [Nat.bits_append_bit n b hbit, digits]
    rw [Nat.bit_val] at hn
    refine Trace.append (ih (by omega)) ?_
    rw [digits_spec]
    have c0 : Bdd (column i (n : ℤ)) B :=
      column_bound (by rw [abs_of_nonneg (by positivity)]; omega)
    have c1 : Bdd (column i ((n : ℤ) + n)) B :=
      column_bound (by rw [abs_of_nonneg (by positivity)]; omega)
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Trace, step, column_add]
      exact ⟨⟨hs.1,c0⟩, hs.1, c1⟩
    | true =>
      simp only [ite_true, Trace, step, basis, column_add]
      simp only [Bool.toNat_true] at hn
      have c2 : Bdd (column i ((n : ℤ) + n + 1)) B :=
        column_bound (by rw [abs_of_nonneg (by positivity)]; omega)
      exact ⟨⟨hs.1,c0⟩, ⟨hs.1,c1⟩, hs.1, c2⟩

theorem piece_spec (i : Fin m) (z : ℤ) (s : Z m × Z m) :
    exec basis s (piece i z) = (s.1 + column i z, column i |z|) := by
  rw [piece, exec_append, digits_spec, Int.natCast_natAbs]
  split <;> rename_i h
  · have he : column i |z| = -column i z := by
      funext j
      simp only [Pi.neg_apply, column, abs_of_neg h]
      split <;> simp
    simp [exec, step, he]
  · simp [exec, step, abs_of_nonneg (not_lt.mp h)]

theorem piece_trace (i : Fin m) (z : ℤ) (hs : bounded B s) (hz : |z| ≤ B)
    (ht : Bdd (s.1 + column i z) B) : Trace B s (piece i z) := by
  have hb : (z.natAbs : ℤ) ≤ B := by rwa [Int.natCast_natAbs]
  have h := digits_trace i z.natAbs hs hb
  have he : bounded B (exec basis s (piece i z)) := by
    rw [piece_spec]
    exact ⟨ht, column_bound (by simpa using hz)⟩
  rw [piece, exec_append] at he
  rw [piece]
  apply Trace.append h
  rw [Trace, Trace]
  exact ⟨h.last, he⟩

def restrict (z : Z m) (is : List (Fin m)) : Z m :=
  fun i => if i ∈ is then z i else 0

private theorem restrict_cons (z : Z m) {is : List (Fin m)} {i : Fin m} (hi : i ∉ is) :
    restrict z is + column i (z i) = restrict z (i::is) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [restrict, column, hi]
  · simp [restrict, column, h]

theorem assemble_spec (z : Z m) {is : List (Fin m)} (h : is.Nodup) :
    (exec basis (0,0) (assemble z is)).1 = restrict z is := by
  induction is with
  | nil =>
    funext i
    simp [exec, assemble, restrict]
  | cons i is ih =>
    obtain ⟨hi,his⟩ := List.nodup_cons.mp h
    rw [assemble, exec_append, piece_spec]
    exact (congrArg (· + column i (z i)) (ih his)).trans (restrict_cons z hi)

theorem assemble_trace {z : Z m} (hz : Bdd z B) (hB : 0 ≤ B)
    {is : List (Fin m)} (h : is.Nodup) : Trace B (0,0) (assemble z is) := by
  induction is with
  | nil =>
    have hzero : Bdd (0 : Z m) B := fun _ => by simpa using hB
    exact ⟨hzero,hzero⟩
  | cons i is ih =>
    obtain ⟨hi,his⟩ := List.nodup_cons.mp h
    rw [assemble]
    apply Trace.append (ih his)
    apply piece_trace i (z i) (ih his).last (hz i)
    rw [assemble_spec z his, restrict_cons z hi]
    intro j
    rw [restrict]
    split
    · exact hz j
    · simpa using hB

theorem program_spec (z : Z m) : (exec basis (0,0) (program z)).1 = z := by
  rw [program, assemble_spec z (List.nodup_finRange m)]
  funext i
  simp [restrict]

theorem program_trace {z : Z m} (hz : Bdd z B) (hB : 0 ≤ B) :
    Trace B (0,0) (program z) :=
  assemble_trace hz hB (List.nodup_finRange m)

noncomputable def evaluate (w : R m) (t : Z m × Z m) : ℝ × ℝ :=
  (val w t.1, val w t.2)

private theorem compare_step (w : R m) (t : Z m × Z m) (op : Op m) :
    step w (evaluate w t) op = evaluate w (step basis t op) := by
  cases op with
  | clear => simp [evaluate, step, val]
  | twice => simp [evaluate, step, val, mul_add, Finset.sum_add_distrib]
  | plus => simp [evaluate, step, val, mul_add, Finset.sum_add_distrib]
  | minus => simp [evaluate, step, val, mul_sub, Finset.sum_sub_distrib]
  | readAdd i =>
    have hb : val w (basis i) = w i := by
      simp [basis, column, val]
    have ha (x y : Z m) : val w (x+y) = val w x + val w y := by
      simp [val, mul_add, Finset.sum_add_distrib]
    simp [evaluate, step, ha, hb]

theorem compare_exec (w : R m) (t : Z m × Z m) (p : List (Op m)) :
    exec w (evaluate w t) p = evaluate w (exec basis t p) := by
  induction p generalizing t with
  | nil => rfl
  | cons op p ih =>
    change exec w (step w (evaluate w t) op) p = evaluate w (exec basis (step basis t op) p)
    rw [compare_step, ih]

theorem compare_zero (w : R m) (p : List (Op m)) :
    exec w (0,0) p = evaluate w (exec basis (0,0) p) := by
  rw [← compare_exec]
  simp [evaluate, val]

/-- At every prefix both concrete registers are evaluations of integer
linear forms obeying the original bound. -/
theorem prefix_bound {z : Z m} (hz : Bdd z B) (hB : 0 ≤ B)
    (w : R m) (hp : program z = p ++ q) :
    ∃ a b : Z m, Bdd a B ∧ Bdd b B ∧ exec w (0,0) p = (val w a, val w b) := by
  have hh := program_trace hz hB
  rw [hp] at hh
  exact ⟨_,_,hh.prefix.1,hh.prefix.2,compare_zero w p⟩

private theorem digits_length (i : Fin m) (bs : List Bool) :
    (digits i bs).length ≤ 2*bs.length+1 := by
  induction bs with
  | nil => simp [digits]
  | cons b bs ih =>
    rw [digits,List.length_append,List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      List.length_cons,List.length_nil] <;> omega

private theorem piece_length (i : Fin m) {z : ℤ} {d : ℕ} (hz : |z| ≤ 2^d) :
    (piece i z).length ≤ 2*d+4 := by
  have hn : z.natAbs ≤ 2^d := by
    have h : (z.natAbs : ℤ) ≤ 2^d := by rwa [Int.natCast_natAbs]
    exact_mod_cast h
  have hpos : 0 < (2:ℕ)^d := by positivity
  have hsize : z.natAbs.size ≤ d+1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  have he := digits_length i z.natAbs.bits
  rw [Nat.size_eq_bits_len] at he
  rw [piece, List.length_append, List.length_singleton]
  omega

theorem program_length {z : Z m} {d : ℕ} (hz : Bdd z (2^d)) :
    (program z).length ≤ m * (2*d+4) := by
  have h (is : List (Fin m)) : (assemble z is).length ≤ is.length * (2*d+4) := by
    induction is with
    | nil => simp [assemble]
    | cons i is ih =>
      rw [assemble, List.length_append, List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add ih (piece_length i (hz i))
  simpa [program] using h (List.finRange m)

end AddMachine

/-- Two registers, signed additions, and one nonnegativity test. The step
count charges all real instructions and the test. -/
noncomputable def evalSign (w : R m) (z : Z m) : Bool × ℕ :=
  let p := AddMachine.program z
  let t := AddMachine.exec w (0,0) p
  (decide (0 ≤ t.1), p.length + 1)

theorem evalSign_spec (w : R m) (z : Z m) : (evalSign w z).1 = signOracle w z := by
  simp only [evalSign, signOracle, AddMachine.compare_zero,
    AddMachine.evaluate, AddMachine.program_spec]

theorem evalSign_steps (w : R m) {z : Z m} {d : ℕ} (hz : Bdd z (2^d)) :
    (evalSign w z).2 ≤ m * (2*d+4) + 1 :=
  Nat.add_le_add_right (AddMachine.program_length hz) 1

namespace SignPlan

variable {α : Type}

/-- Replace every sign observation in a plan by the addition program.
The counter tracks real instructions on the chosen branch. -/
noncomputable def runReal (w : R m) : SignPlan m α → α × ℕ
  | .ret a => (a, 0)
  | .ask z next =>
    let test := evalSign w z
    let tail := runReal w (next test.1)
    (tail.1, test.2 + tail.2)

theorem runReal_spec (w : R m) (p : SignPlan m α) :
    (runReal w p).1 = run (signOracle w) p := by
  induction p with
  | ret => rfl
  | ask z next ih =>
    rw [runReal, run, ← evalSign_spec]
    exact ih _

theorem runReal_steps (w : R m) {p : SignPlan m α} {B : ℤ} {k d : ℕ}
    (h : Safe B k p) (hB : B ≤ 2^d) :
    (runReal w p).2 ≤ k * (m * (2*d+4) + 1) := by
  induction p generalizing k with
  | ret => exact Nat.zero_le _
  | ask z next ih =>
    rw [Safe, Valid] at h
    have hz : Bdd z (2^d) := fun i => (h.1 i).trans hB
    have hk := h.2.1
    rw [runReal]
    exact (Nat.add_le_add (evalSign_steps w hz)
      (ih (evalSign w z).1 (h.2.2 _))).trans (by
        rw [Nat.add_comm, ← Nat.succ_mul, show (k - 1).succ = k by omega])

end SignPlan
end StrongFace
