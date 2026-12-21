-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import RationalLP.RankMatrixData
public import RationalLP.Codec
public import Mathlib.Data.Rat.Floor
meta import RationalLP.RankMatrixData
meta import RationalLP.Codec
meta import Mathlib.Data.Rat.Floor

@[expose] public section

/-! Polynomial bit cost of one integer contraction and the transposed
matrix product. The output sizes over many steps are bounded separately. -/
namespace RationalLP.Strict
open Turing.MultiTapeTM ComputableInPolyTime

abbrev stateEnc := encProd (encList (encList encIntBin)) (encList encIntBin)
abbrev rowEnc := encList encIntBin
abbrev arrayEnc := encList rowEnc

theorem start_time : ComputableInPolyTime start encUnary stateEnc := by
  have p := fst (encProd encUnary encUnary) encUnary
  have eq := p.snd'.decide_eq' (snd _ _)
  have row := listTabulate (g := fun z j => if decide (z.2 = j) then (1:ℤ) else 0)
    (fst encUnary encUnary) (eq.ite (const (encOut := encIntBin) 1) (const 0))
  exact (listTabulate (g := fun d i =>
    (List.range d).map fun j => if decide (i = j) then (1:ℤ) else 0) id' row).prod
    (replicate id' (const 0))

theorem dotRow_time : ComputableInPolyTime (fun z : List ℤ × List ℤ => dotRow z.1 z.2)
    (encProd rowEnc rowEnc) encIntBin := by
  have p := fst (encProd rowEnc rowEnc) encUnary
  have a := listGetDWithInput p.fst' (snd _ _) 0
  have b := listGetDWithInput p.snd' (snd _ _) 0
  exact intBin_sum.comp (listTabulate
    (g := fun z i => z.1.getD i 0 * z.2.getD i 0)
    ((length_list encIntBin).comp (fst _ _)) (intBin_mul' a b))

theorem act_time : ComputableInPolyTime (fun s : State => act s.1 s.2)
    stateEnc rowEnc := by
  have s := fst stateEnc rowEnc
  exact mapWithInput (f := fun z r => dotRow r z.2) (fst _ _)
    (dotRow_time.comp ((snd _ _).prod s.snd'))

theorem priceVec_time : ComputableInPolyTime priceVec stateEnc (encList encIntBin) := by
  have s := fst stateEnc encUnary
  have j := (fst (encProd stateEnc encUnary) rowEnc).snd'
  have col := mapWithInput (f := fun z r => r.getD z.2 0) s.fst'
    (listGetDWithInput (snd _ _) j 0)
  exact listTabulate (g := fun (s : State) j => dotRow s.2 (s.1.map fun (r : List ℤ) => r.getD j 0))
    ((length_list encIntBin).comp (snd arrayEnc rowEnc)) (dotRow_time.comp (s.snd'.prod col))

private theorem quotient_time {α : Type} {src : α ↪ List Bool} {num : α → ℤ} {den : α → ℕ}
    (hn : ComputableInPolyTime num src encIntBin) (hd : ComputableInPolyTime den src encNat) :
    ComputableInPolyTime (fun x => num x / (den x : ℤ)) src encIntBin := by
  apply (rat_floor' (rat_div' (rat_intCast.comp hn) (rat_natCast.comp hd))).of_enc_eq
  intro x
  apply congrArg encIntBin
  symm
  change ⌊(num x : ℚ) / den x⌋ = _
  rw [Int.floor_div_natCast,Int.floor_intCast]

private theorem scale_time {α : Type} {src : α ↪ List Bool} {m N : α → ℕ}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime N src encUnary) :
    ComputableInPolyTime (fun x => scale (m x) (N x)) src encUnary :=
  unary_mul' (unary_mul' (const 8) hm) hn

private theorem denom_time {α : Type} {src : α ↪ List Bool} {m N : α → ℕ}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime N src encUnary) :
    ComputableInPolyTime (fun x => denom (m x) (N x)) src encUnary := by
  have k := scale_time hm hn
  simp only [denom, block, sq]
  exact unary_mul' (unary_mul' (unary_mul' (const 64) (unary_mul' hm hm)) hn)
    (unary_mul' k k)

theorem normalized_time :
    ComputableInPolyTime (fun z : ℕ × List ℤ => normalized z.1 z.2)
      (encProd encUnary rowEnc) rowEnc := by
  have p := fst (encProd encUnary rowEnc) encIntBin
  have d := RationalLP.Codec.maximum_time.comp ((ComputableInPolyTime.map intBin_natAbs).comp p.snd')
  have k := intBin_natCast_unary.comp
    (scale_time ((length_list encIntBin).comp p.snd') p.fst')
  exact mapWithInput (f := fun z t =>
    (scale z.2.length z.1 : ℤ) * t / ((z.2.map Int.natAbs).foldl max 0 : ℕ))
    (snd _ _) (quotient_time (intBin_mul' k (snd _ _)) d)

theorem changeRows_time :
    ComputableInPolyTime (fun z : ℕ × List ℤ => changeRows z.1 z.2)
      (encProd encUnary rowEnc) arrayEnc := by
  have p := fst (encProd (encProd encUnary rowEnc) encUnary) encUnary
  have e := p.snd'.decide_eq' (snd _ _)
  have v := p.fst'.snd'
  have D := intBin_natCast_unary.comp
    (denom_time ((length_list encIntBin).comp v) p.fst'.fst')
  have a := listGetDWithInput v p.snd' 0
  have b := listGetDWithInput v (snd _ _) 0
  have n := (length_list encIntBin).comp (snd encUnary rowEnc)
  have row := listTabulate (g := fun (z : (ℕ × List ℤ) × ℕ) j =>
    (if decide (z.2 = j) then (denom z.1.2.length z.1.1 : ℤ) else 0) -
      z.1.2.getD z.2 0 * z.1.2.getD j 0)
    (n.comp (fst _ _)) (intBin_sub' (e.ite D (const 0)) (intBin_mul' a b))
  unfold changeRows
  exact listTabulate (g := fun (z : ℕ × List ℤ) i => (List.range z.2.length).map fun j =>
    (if decide (i = j) then (denom z.2.length z.1 : ℤ) else 0) -
      z.2.getD i 0 * z.2.getD j 0) n row

private theorem add_time :
    ComputableInPolyTime (fun z : List ℤ × List ℤ =>
      (List.range z.1.length).map fun i => z.1.getD i 0 + z.2.getD i 0)
      (encProd rowEnc rowEnc) rowEnc := by
  have p := fst (encProd rowEnc rowEnc) encUnary
  have a := listGetDWithInput p.fst' (snd _ _) 0
  have b := listGetDWithInput p.snd' (snd _ _) 0
  exact listTabulate (g := fun (z : List ℤ × List ℤ) i => z.1.getD i 0 + z.2.getD i 0)
    ((length_list encIntBin).comp (fst _ _)) (intBin_add' a b)

theorem move_time : ComputableInPolyTime (fun z : ℕ × State × List ℤ => move z.1 z.2.1 z.2.2)
    (encProd encUnary (encProd stateEnc (encList encIntBin))) stateEnc := by
  let src := encProd encUnary (encProd stateEnc rowEnc)
  have z := id' (encIn := src)
  have s := z.snd'.fst'
  have v := normalized_time.comp (z.fst'.prod (act_time.comp (s.fst'.prod z.snd'.snd')))
  have rows := changeRows_time.comp (z.fst'.prod v)
  have update := mapWithInput (f := fun z r => priceVec (z.2.1.1,r)) rows
    (priceVec_time.comp ((s.fst'.comp (fst _ _)).prod (snd _ _)))
  have next := add_time.comp (s.snd'.prod v)
  unfold move
  exact update.prod next

-- The second entry rounds down to -6. The nonsymmetric example also
-- checks the orientation of the objective sent to the optimizer.
#guard move 1 (start 2) [3,-1] = ([[65280,96],[96,65500]],[16,-6])
#guard priceVec ([[2,-1],[3,4]],[-2,5]) = [11,22]
#guard normalized 1 [0,0] = [0,0]
#guard move 1 (start 0) [] = ([],[])

end RationalLP.Strict
