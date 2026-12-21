-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.Feasibility
public import RationalLP.Tidy

@[expose] public section

/-!
The bit interface for rational linear feasibility. The number of
variables is unary, and the coefficients and right sides use reduced
binary rational encodings. Variables are unrestricted in sign. Neither
the number of variables nor the number of inequalities has to be positive.
-/
namespace RationalLP
open Turing.MultiTapeTM ComputableInPolyTime

def decoder : Decoder qSysEnc :=
  Decoder.unary.pair (Decoder.rat.list.pair Decoder.rat).list

def input {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) : List Bool :=
  qSysEnc (n,List.ofFn fun i => (List.ofFn (A i),b i))

/-- The output is always a single bit. -/
def decideBits (w : List Bool) : List Bool := [qfeas (decoder.decode w)]

theorem decideBits_time : TidyPolyTime decideBits := by
  have yes := qfeas_time.comp decoder.computableInPolyTime
  have one := (cons encBool).comp (yes.prod (const []))
  exact tidy ((bits_encList_polyTime encBool).2.comp one)

theorem decideBits_spec {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    decideBits (input A b) = [true] ↔
      ∃ x : Fin n → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i := by
  rw [decideBits,input,decoder.decode_enc]
  simp only [List.cons.injEq, and_true, qfeas_spec]

/-- A fixed finite machine for all dimensions. The running time includes
the cost of reading the input and restoring the work tapes. -/
theorem turing_machine :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      (∀ w : List Bool, tm.ComputesTidilyInTimeAndSpace w (decideBits w)
        (C * (w.length + 1)^D) (C * (w.length + 1)^D)) ∧
      (∀ {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ),
        decideBits (input A b) = [true] ↔
          ∃ x : Fin n → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i) := by
  obtain ⟨C,D,k,Q,hQ,tm,run⟩ := decideBits_time
  exact ⟨k,C,D,Q,hQ,tm,run,fun A b => decideBits_spec A b⟩

end RationalLP
