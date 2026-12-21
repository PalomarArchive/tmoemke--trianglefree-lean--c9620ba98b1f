-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.RankOracleCore
public import BitMatch.Raw
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

@[expose] public section

/-! Polynomial time for computing a strict row and preparing a new
weighted instance. All lists have total semantics even if malformed. -/
namespace BitMatch.Rank
open Turing.MultiTapeTM ComputableInPolyTime

private theorem productDen_time :
    ComputableInPolyTime productDen (encList encRat) encNat :=
  binary_prod.comp (.map rat_den)

private theorem coeff_time :
    ComputableInPolyTime (fun b : Bool => if b then (1 : ℤ) else 0)
      encBool encIntBin :=
  id'.ite (const 1) (const 0)

private theorem toRow_time :
    ComputableInPolyTime (fun z : List ℚ × List Bool => toRow z.1 z.2)
      (encProd (encList encRat) (encList encBool)) (encList encIntBin) := by
  have p := fst (encProd (encList encRat) (encList encBool)) (encProd encRat encBool)
  have w := snd (encProd (encList encRat) (encList encBool)) (encProd encRat encBool)
  have d := productDen_time.comp p.fst'
  exact mapWithInput
    (f := fun (z : List ℚ × List Bool) (a : ℚ × Bool) => (a.1 * (productDen z.1 : ℚ)).num -
        (productDen z.1 : ℤ) * (if a.2 then 1 else 0))
    (zip encRat encBool)
    (intBin_sub' (rat_num.comp (rat_mul' w.fst' (rat_natCast.comp d)))
      (intBin_mul' (intBin_natCast.comp d) (coeff_time.comp w.snd')))

private theorem inner_time :
    ComputableInPolyTime (fun z : List ℤ × List ℤ => inner z.1 z.2)
      (encProd (encList encIntBin) (encList encIntBin)) encIntBin :=
  intBin_sum.comp ((ComputableInPolyTime.map intBin_mul).comp (zip _ _))

private theorem weight_time :
    ComputableInPolyTime (fun z : List ℤ × List Bool => weight z.1 z.2)
      (encProd (encList encIntBin) (encList encBool)) encIntBin :=
  inner_time.comp (((ComputableInPolyTime.map coeff_time).comp (snd _ _)).prod (fst _ _))

private theorem judge_time :
    ComputableInPolyTime (fun z : List ℚ × List ℤ × List Bool => judge z.1 z.2.1 z.2.2)
      (encProd (encList encRat) (encProd (encList encIntBin) (encList encBool)))
      (encProd encBool (encList encIntBin)) := by
  have z := snd (encList encRat) (encProd (encList encIntBin) (encList encBool))
  have a := toRow_time.comp ((fst _ _).prod z.snd')
  have b := weight_time.comp z
  exact (intBin_lt' (const 0) (inner_time.comp (a.prod z.fst'))).ite
    ((const true).prod ((cons encIntBin).comp (b.prod z.fst'))) ((const false).prod a)

private theorem emptyCut_time :
    ComputableInPolyTime emptyCut (encList encIntBin) (encProd encBool (encList encIntBin)) :=
  (const true).prod ((cons encIntBin).comp ((const (-1)).prod
    (replicate (length_list encIntBin) (const 0))))

def askWith (f : List Bool → List Bool) (mode : Bool) (x : Raw.Input) (p : List ℤ) :
    Bool × List ℤ :=
  let ans := f (mode :: Raw.pack (x.1, x.2.1, p.map (fun k : ℤ => (k : ℚ))))
  if mode then
    if ans.headD false then judge x.2.2 p ans.tail else emptyCut p
  else judge x.2.2 p ans

theorem askWith_time {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime
      (fun z : Bool × Raw.Input × List ℤ => askWith f z.1 z.2.1 z.2.2)
      (encProd encBool (encProd Raw.inputEnc (encList encIntBin)))
      (encProd encBool (encList encIntBin)) := by
  have mode := fst encBool (encProd Raw.inputEnc (encList encIntBin))
  have z := snd encBool (encProd Raw.inputEnc (encList encIntBin))
  have x := z.fst'
  have p := z.snd'
  have w := (ComputableInPolyTime.map rat_intCast).comp p
  have packed := Raw.pack_time.comp (x.fst'.prod (x.snd'.fst'.prod w))
  have ans := hf.comp (bitsCons mode packed)
  have ok := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp ans
  have list := (bits_encList_polyTime encBool).1
  have h := mode.ite (ok.ite
    (judge_time.comp (x.snd'.snd'.prod (p.prod (list.comp (bitsTail.comp ans)))))
    (emptyCut_time.comp p))
    (judge_time.comp (x.snd'.snd'.prod (p.prod (list.comp ans))))
  simpa only [Function.comp_def, askWith] using h

end BitMatch.Rank
