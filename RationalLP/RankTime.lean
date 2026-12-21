-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import RationalLP.RankLoop
public import RationalLP.RankMatrix

@[expose] public section

/-! The length guard bounds the persistent state, including on malformed
inputs. The caller supplies the row query and the two unary parameters. -/
namespace RationalLP.Strict
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {src : α ↪ List Bool} {dim width : α → ℕ} {ask : α → Query}

theorem search_time (D : ComputableInPolyTime dim src encUnary)
    (W : ComputableInPolyTime width src encUnary)
    (Q : ComputableInPolyTime (fun z : α × List ℤ => ask z.1 z.2)
      (encProd src (encList encIntBin)) (encProd encBool (encList encIntBin))) :
    ComputableInPolyTime (fun z => search (ask z) (dim z) (width z)) src (encList encIntBin) := by
  let count (z : α) := rounds (dim z) (width z)
  have N : ComputableInPolyTime count src encUnary := by
    have sq := (unary_pow 2).comp D
    have g := unary_add' (unary_add' W sq) (const 3)
    exact unary_mul' (unary_mul' (const 64) sq)
      (unary_add' (unary_add' sq (unary_mul' g D)) (const 1))
  have step : ComputableInPolyTime
      (fun p : α × State => update (ask p.1) (dim p.1) (count p.1) p.2)
      (encProd src storeCode) storeCode := by
    have z := fst src storeCode
    have s := snd src storeCode
    have ans := Q.comp (z.prod (priceVec_time.comp s))
    have next := move_time.comp ((N.comp z).prod (s.prod ans.snd'))
    have len := (encoding_length storeCode).comp next
    have bound := limit_time.comp ((D.comp z).prod (N.comp z))
    exact ans.fst'.ite s ((unary_le' len bound).ite next s)
  have loop := iterateWith
    (step := fun z s => update (ask z) (dim z) (count z) s)
    id' ((unary_pow 2).comp N) (start_time.comp D)
    step (limit_time.comp (D.prod N)).polyBounded
    (fun z i _ => iterate_length (ask z) (dim z) (count z) i)
  have ans := Q.comp ((id' (encIn := src)).prod (priceVec_time.comp loop))
  exact ans.fst'.ite ans.snd' (const [])

end RationalLP.Strict
