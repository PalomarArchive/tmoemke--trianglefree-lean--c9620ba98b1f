-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Raw
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import BitMatch.SearchBounds
public import TriangleFree.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import RationalLP.Tidy

@[expose] public section

/-!
Run the normalized direction step for the uniform number of rounds.
All intermediate lists have at most one bit per edge, even on malformed
inputs. The matching output is a bit per edge. A successful factor output
has an additional leading true bit, and failure is the single false bit.
-/
namespace BitMatch.Outer
open Turing.MultiTapeTM ComputableInPolyTime TriangleFree

abbrev Update := Raw.Input × List Bool → List Bool

def input {n m : ℕ} (G : Graph n m) (w : Vec m) : Raw.Input :=
  (n, List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)), List.ofFn w)

/-- The update must preserve the state length bound on arbitrary input data.
Its semantic obligation concerns only feasible words on valid graphs. -/
abbrev Short (step : Update) :=
  ∀ p, (step p).length ≤ max p.1.2.1.length p.2.length

abbrev Timed (step : Update) :=
  ComputableInPolyTime step (encProd Raw.inputEnc (encList encBool)) (encList encBool)

def Steps (step : Update) : Prop :=
  ∀ {n m : ℕ} (G : Graph n m) (w : Vec m) (M : Word m), G.Feasible M →
    ∃ (K : Vec m → Prop) (r : Reply m), Exact G.family M K ∧ Correct M K w r ∧
      step (input G w, List.ofFn M) = List.ofFn (advance M r)

def solve (step : Update) (x : Raw.Input) : List Bool :=
  let m := x.2.1.length
  (fun old => step (x, old))^[rounds m] (List.replicate m false)

def adjusted (x : Raw.Input) : Raw.Input := (x.1, x.2.1, bonusWeights x.2.2)

def finish (n : ℕ) (edges : List Bool) : List Bool :=
  if decide (edges.count true = n) then true :: edges else [false]

def matching (step : Update) (raw : List Bool) : List Bool :=
  solve step (Raw.parse raw)

def factor (step : Update) (raw : List Bool) : List Bool :=
  let x := Raw.parse raw
  finish x.1 (solve step (adjusted x))

private theorem rounds_time : ComputableInPolyTime rounds encUnary encUnary := by
  have lg : ComputableInPolyTime Nat.log2 encUnary encUnary := by
    simpa only [show Nat.log2 = Nat.log 2 from funext fun _ => Nat.log2_eq_log_two]
      using unary_log_two
  have small := unary_min.comp ((unary_mul' (const 2) id').prod
    (unary_mul' (const 4) (unary_add' lg (const 1))))
  exact unary_mul' (unary_mul' small id') id'

variable {step : Update}

private theorem length_iter (hlen : Short step) (x : Raw.Input) (i : ℕ) :
    ((fun old => step (x, old))^[i] (List.replicate x.2.1.length false)).length ≤
      x.2.1.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (hlen _).trans (max_le le_rfl ih)

theorem solve_time (htime : Timed step) (hlen : Short step) :
    ComputableInPolyTime (solve step) Raw.inputEnc (encList encBool) := by
  have m := (length_list (encProd encUnary encUnary)).comp (id' (encIn := Raw.inputEnc)).snd'.fst'
  have init := replicate m (const (encOut := encBool) false)
  have size := unary_mul' m (const 3)
  refine iterateWith (step := fun x old => step (x, old)) id' (rounds_time.comp m) init htime
    size.polyBounded ?_
  intro x i _
  rw [length_encList_of_forall _ _ (k := 1) (fun _ _ => rfl)]
  exact Nat.mul_le_mul_right _ (length_iter hlen x i)

private theorem adjusted_time : ComputableInPolyTime adjusted Raw.inputEnc Raw.inputEnc :=
  let x := id' (encIn := Raw.inputEnc)
  x.fst'.prod (x.snd'.fst'.prod (bonusWeights_time.comp x.snd'.snd'))

private theorem finish_time :
    ComputableInPolyTime (fun z : ℕ × List Bool => finish z.1 z.2)
      (encProd encUnary (encList encBool)) (encList encBool) := by
  have xs := snd encUnary (encList encBool)
  have cmp := decide_eq' (countWithInput xs (const true)) (fst _ _)
  exact cmp.ite ((cons encBool).comp ((const true).prod xs)) (const [false])

theorem matching_time (htime : Timed step) (hlen : Short step) :
    ComputableInPolyTime (matching step) encBits encBits :=
  (bits_encList_polyTime encBool).2.comp ((solve_time htime hlen).comp Raw.parse_time)

theorem factor_time (htime : Timed step) (hlen : Short step) :
    ComputableInPolyTime (factor step) encBits encBits :=
  (bits_encList_polyTime encBool).2.comp (finish_time.comp (Raw.parse_time.fst'.prod
    ((solve_time htime hlen).comp (adjusted_time.comp Raw.parse_time))))

theorem matching_tidy (htime : Timed step) (hlen : Short step) :
    RationalLP.TidyPolyTime (matching step) :=
  RationalLP.tidy (matching_time htime hlen)

theorem factor_tidy (htime : Timed step) (hlen : Short step) :
    RationalLP.TidyPolyTime (factor step) :=
  RationalLP.tidy (factor_time htime hlen)

end BitMatch.Outer
