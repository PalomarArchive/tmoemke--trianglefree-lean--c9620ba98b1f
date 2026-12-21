-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.RankOracleSpec
public import BitMatch.Theorem

@[expose] public section

/-! A true response contains an integer right-hand side followed by
the coefficients of a separating inequality. A false response gives a
violated row for the next step of the search. -/
namespace BitMatch.Rank
open TriangleFree TriangleFree.Strong Turing.MultiTapeTM

def ask (mode : Bool) (x : Raw.Input) (p : List ℤ) : Bool × List ℤ :=
  askWith (machine 462) mode x p

theorem ask_time :
    ComputableInPolyTime (fun z : Bool × Raw.Input × List ℤ => ask z.1 z.2.1 z.2.2)
      (encProd encBool (encProd Raw.inputEnc (encList encIntBin)))
      (encProd encBool (encList encIntBin)) :=
  askWith_time (dispatch_poly (step_time 462) (step_short 462))

theorem ask_spec {n m : ℕ} (G : Graph n m) (mode : Bool) (x : Vec m) (p : Fin m → ℤ) :
    (∃ (q : Fin m → ℤ) (b : ℤ),
      ask mode (Outer.input G x) (List.ofFn p) = (true,b :: List.ofFn q) ∧
      (∀ z ∈ hull (family G mode), z ⬝ᵥ castRow q ≤ (b : ℝ)) ∧
      (b : ℝ) < lift x ⬝ᵥ castRow q) ∨
    ∃ M, family G mode M ∧
      ask mode (Outer.input G x) (List.ofFn p) = (false,List.ofFn (row x M)) ∧
      row x M ⬝ᵥ p ≤ 0 :=
  askWith_spec (machine_spec 462 le_rfl) G mode x p

end BitMatch.Rank
