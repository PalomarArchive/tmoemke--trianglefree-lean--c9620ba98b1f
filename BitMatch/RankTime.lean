-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import BitMatch.RankLoop
public import RationalLP.RankTime
public import BitMatch.RankOracleSpec
public import BitMatch.Length

@[expose] public section

/-! The guard after each integer update gives a polynomial bound on
the persistent state even for malformed graph data. The proof of
`search_spec` shows it cannot interfere on a valid input. -/
namespace BitMatch.Rank
open TriangleFree TriangleFree.Strong Turing.MultiTapeTM ComputableInPolyTime

open RationalLP.Strict (search)

abbrev Job := Bool × Raw.Input
abbrev jobEnc := encProd encBool Raw.inputEnc
def dimension (z : Job) := z.2.2.1.length
def width (z : Job) := (Raw.pack z.2).length + 1
def request (z : Job) (f : List Bool → List Bool) := askWith f z.1 z.2

private theorem dim_time : ComputableInPolyTime dimension jobEnc encUnary :=
  (length_list (encProd encUnary encUnary)).comp (snd encBool Raw.inputEnc).snd'.fst'

private theorem width_time : ComputableInPolyTime width jobEnc encUnary :=
  unary_add' (length_bits.comp (Raw.pack_time.comp (snd encBool Raw.inputEnc))) (const 1)


variable {f : List Bool → List Bool}

def output (f : List Bool → List Bool) (z : Job) : List ℤ :=
  search (request z f) (dimension z) (width z)

theorem output_time (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (output f) jobEnc (encList encIntBin) := by
  apply RationalLP.Strict.search_time (ask := fun z => request z f) dim_time width_time
  let z := fst jobEnc (encList encIntBin)
  exact (askWith_time hf).comp (z.fst'.prod (z.snd'.prod (snd _ _)))

def parseJob (raw : List Bool) : Job := (raw.headD false, Raw.parse raw.tail)

/-- The empty string certifies membership. Otherwise the output encodes
the integer right hand side followed by the coefficients in edge order. -/
def separateWith (f : List Bool → List Bool) (raw : List Bool) : List Bool :=
  encList encIntBin (output f (parseJob raw))

theorem separateWith_time (hf : ComputableInPolyTime f encBits encBits) :
    RationalLP.TidyPolyTime (separateWith f) := by
  have h : ComputableInPolyTime parseJob encBits jobEnc :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).prod
      (Raw.parse_time.comp bitsTail)
  exact RationalLP.tidy (((output_time hf).comp h).of_enc_eq (by intro; rfl))

theorem output_spec (ok : Solves f) {n m : ℕ} (G : Graph n m) (x : Vec m) (mode : Bool) :
    Answer (family G mode) x (output f (mode,Outer.input G x)) := by
  have big := (Outer.input_length_bounds G x mode).1
  unfold output dimension
  rw [show (Outer.input G x).2.1.length = m by simp [Outer.input]]
  apply search_spec (askWith_spec ok G mode x)
  change weightBits x + 1 ≤ (Raw.pack (Outer.input G x)).length + 1
  rw [List.length_cons] at big
  omega

theorem separateWith_spec (ok : Solves f) {n m : ℕ} (G : Graph n m) (x : Vec m) (mode : Bool) :
    let a := separateWith f (mode :: instanceBits G x)
    let P := hull (family G mode)
    (a = [] ∧ lift x ∈ P) ∨ ∃ (q : Fin m → ℤ) (b : ℤ),
      a = encList encIntBin (b :: List.ofFn q) ∧
      (∀ z ∈ P, z ⬝ᵥ castRow q ≤ (b : ℝ)) ∧ (b : ℝ) < lift x ⬝ᵥ castRow q := by
  have e : parseJob (mode :: instanceBits G x) = (mode,Outer.input G x) := by
    simp [parseJob,instanceBits]
  dsimp only [separateWith]
  rw [e]
  rcases output_spec ok G x mode with ⟨eq,h⟩|⟨q,b,eq,h⟩
  · rw [eq]
    exact .inl ⟨rfl,h⟩
  · exact .inr ⟨q,b,congrArg (encList encIntBin) eq,h⟩

end BitMatch.Rank
