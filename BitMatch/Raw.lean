-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
meta import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

@[expose] public section

/-!
Input words contain a unary number of vertices, a list of pairs of unary
vertex labels, and a list of signed binary rational edge weights. Decoding
is total. The correctness theorem for graphs uses only the left inverse,
so it does not prescribe a meaning for malformed bit strings.
-/
namespace BitMatch.Raw
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := ℕ × List (ℕ × ℕ) × List ℚ
abbrev inputEnc : Input ↪ List Bool :=
  encProd encUnary (encProd (encList (encProd encUnary encUnary)) (encList encRat))

def decoder : Decoder inputEnc :=
  Decoder.unary.pair ((Decoder.unary.pair Decoder.unary).list.pair Decoder.rat.list)

def parse (raw : List Bool) : Input := decoder.decode raw
def pack (x : Input) : List Bool := inputEnc x

theorem parse_time : ComputableInPolyTime parse encBits inputEnc :=
  decoder.computableInPolyTime

theorem pack_time : ComputableInPolyTime pack inputEnc encBits :=
  (id' (encIn := inputEnc)).of_enc_eq (by intro x; rfl)

@[simp] theorem parse_pack (x : Input) : parse (pack x) = x := decoder.decode_enc x

#guard parse (pack (3, [(0,1), (0,2)], [0, -3/7])) = (3, [(0,1), (0,2)], [0, -3/7])
#guard parse (pack (0, [], [])) = (0, [], [])
#guard parse [] = (0, [], [])

end BitMatch.Raw
