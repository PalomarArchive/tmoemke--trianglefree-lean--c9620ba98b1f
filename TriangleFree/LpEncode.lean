-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpBlock
public import TriangleFree.DigitsCode

@[expose] public section

namespace TriangleFree

namespace Lp
variable {p r : ℕ}

/-- Two unary dimensions, then separately delimited rational numbers
in matrix row order, right-hand side order, and objective order. -/
def encode (A : Lp p r) : List Bool :=
  dimension p ++ dimension r ++ block (block encodeRat) A.row ++
    block encodeRat A.rhs ++ block encodeRat A.obj

/-- A single code for LPs of all dimensions. -/
def code (X : Σ p r, Lp p r) : List Bool := X.2.2.encode

def decode (s : List Bool) : Option ((Σ p r, Lp p r) × List Bool) := do
  let (p,a) ← readDimension s
  let (r,b) ← readDimension a
  let (row,c) ← readBlock (readBlock decodeRat p) r b
  let (rhs,d) ← readBlock decodeRat r c
  let (obj,e) ← readBlock decodeRat p d
  return (⟨p,r,⟨row,rhs,obj⟩⟩,e)

theorem readVec_append (x : Vec p) (s : List Bool) :
    readBlock decodeRat p (block encodeRat x ++ s) = some (x,s) :=
  readBlock_append _ _ decodeRat_append _ _

theorem readRows_append (x : Fin r → Vec p) (s : List Bool) :
    readBlock (readBlock decodeRat p) r (block (block encodeRat) x ++ s) = some (x,s) :=
  readBlock_append _ _ readVec_append _ _

/-- The suffix law recovers the dimensions as well as all three
fields, and allows consecutive LPs to be decoded without separators. -/
theorem decode_append (X : Σ p r, Lp p r) (s : List Bool) :
    decode (code X ++ s) = some (X,s) := by
  obtain ⟨p,r,row,rhs,obj⟩ := X
  simp only [code,encode,List.append_assoc,decode,readDimension_append,readRows_append,
    readVec_append,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem decode_encode (A : Lp p r) : decode A.encode = some (⟨p,r,A⟩,[]) := by
  simpa only [code,List.append_nil] using decode_append ⟨p,r,A⟩ []

theorem code_append_inj {X Y : Σ p r, Lp p r} {s t : List Bool}
    (h : code X ++ s = code Y ++ t) : X = Y ∧ s = t := by
  simpa only [decode_append,Option.some.injEq,Prod.mk.injEq] using congrArg decode h

theorem code_injective : Function.Injective code := by
  intro X Y h
  exact (code_append_inj (congrArg (· ++ []) h)).1

theorem vec_length (x : Vec p) : (block encodeRat x).length ≤ 3 * weightBits x := by
  rw [weightBits_eq_sum]
  exact block_length _ _ encodeRat_length _

theorem encode_length (A : Lp p r) :
    A.encode.length ≤ 3*A.bitCost + (p+r+2) := by
  have rows := block_length (block encodeRat) weightBits (vec_length (p := p)) A.row
  have rhs := vec_length A.rhs
  have obj := vec_length A.obj
  simp only [encode,List.length_append,dimension_length,bitCost]
  omega

theorem vec_lower (w : Vec p) : 3*p ≤ weightBits w := by
  rw [weightBits_eq_sum]
  have low (i : Fin p) (_ : i ∈ Finset.univ) : 3 ≤ ratBits (w i) := by
    unfold ratBits
    omega
  simpa [mul_comm] using Finset.sum_le_sum low

/-- On the normalized and face LPs the dimensions and a one-bit query
tag fit into the same asymptotic bound, including empty edge sets. -/
theorem tagged_length (A : Lp p r) (tag : Bool) (hr : 2 ≤ r) :
    (tag :: A.encode).length ≤ 4*A.bitCost := by
  have h := A.encode_length
  have u := vec_lower A.rhs
  have v := vec_lower A.obj
  rw [List.length_cons]
  unfold bitCost at h ⊢
  omega

end Lp

end TriangleFree
