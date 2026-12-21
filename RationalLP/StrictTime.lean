-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import RationalLP.StrictRows

@[expose] public section

/-! The two bounds and the tilted rows are computed in binary. Only their
bit length and the dimension are passed to the strict solver in unary. -/
namespace RationalLP
open Turing.MultiTapeTM ComputableInPolyTime

namespace Inequality

abbrev rowEnc := encList encIntBin

private theorem largest_time :
    ComputableInPolyTime largest (encList rowEnc) encNat :=
  Codec.maximum_time.comp ((ComputableInPolyTime.map intBin_natAbs).comp
    (flatten encIntBin))

theorem weightBound_time : ComputableInPolyTime weightBound iSysEnc encNat := by
  have r := id' (encIn := iRowEnc)
  have f := (cons encIntBin).comp (r.snd'.prod r.fst')
  exact largest_time.comp ((ComputableInPolyTime.map f).comp (snd _ _))

private theorem bound_time {r s : ISys → ℕ}
    (hr : ComputableInPolyTime r iSysEnc encUnary)
    (hs : ComputableInPolyTime s iSysEnc encUnary) :
    ComputableInPolyTime (fun a => bound (r a) (s a) (weightBound a)) iSysEnc encNat := by
  have t := binary_pow' (binary_add' weightBound_time (const 1)) (const 2)
  exact binary_mul' (binary_pow' (unary_to_binary.comp hr) hr)
    (binary_pow' (binary_add' (binary_mul' (unary_to_binary.comp hs) t) (const 1)) hr)

theorem cap_time : ComputableInPolyTime cap iSysEnc encNat := by
  have a := id' (encIn := iSysEnc)
  have m := (length_list iRowEnc).comp a.snd'
  exact bound_time (unary_add' (unary_mul' (const 2) a.fst') m) m

theorem factor_time : ComputableInPolyTime factor iSysEnc encNat := by
  have a := id' (encIn := iSysEnc)
  have m := (length_list iRowEnc).comp a.snd'
  have b := bound_time m (unary_succ.comp a.fst')
  exact binary_add' (binary_mul' (unary_to_binary.comp m) b) (const 1)

theorem compile_time : ComputableInPolyTime compile iSysEnc (encList rowEnc) := by
  have a := id' (encIn := iSysEnc)
  have c := intBin_natCast.comp (factor_time.comp (fst iSysEnc iRowEnc))
  have r := snd iSysEnc iRowEnc
  have head := intBin_add' (intBin_mul' c r.snd') (const 1)
  have tail := mapWithInput (f := fun z v => 0 - (factor z.1 : ℤ)*v) r.fst'
    (intBin_sub' (const 0) (intBin_mul' (c.comp (fst _ _)) (snd _ _)))
  have rows := mapWithInput (f := fun a => tilt (factor a)) a.snd'
    ((cons encIntBin).comp (head.prod tail))
  have first := (cons encIntBin).comp ((const 1).prod (replicate a.fst' (const 0)))
  exact (cons rowEnc).comp (first.prod rows)

theorem width_time : ComputableInPolyTime width iSysEnc encUnary :=
  binary_size.comp (binary_mul' (binary_add' (largest_time.comp compile_time) (const 1)) cap_time)

private theorem scan_time :
    ComputableInPolyTime (fun z : ISys × List ℤ => scan (compile z.1) z.2)
      (encProd iSysEnc rowEnc) (encProd encBool rowEnc) := by
  have p := (fst (encProd iSysEnc rowEnc) rowEnc).snd'
  have v := Strict.dotRow_time.comp ((snd _ _).prod p)
  have bad := filterWithInput (test := fun (z : ISys × List ℤ) r => !(decide (0 < Strict.dotRow r z.2)))
    (compile_time.comp (fst iSysEnc rowEnc)) (bool_not.comp (intBin_lt' (const 0) v))
  have empty := ((length_list rowEnc).comp bad).decide_eq' (const 0)
  have first := (ComputableInPolyTime.headD (encA := rowEnc) (encL := encList rowEnc) []).comp bad
  exact empty.ite (const (true,[1])) ((const false).prod first)

end Inequality

theorem idecide_time : ComputableInPolyTime idecide iSysEnc encBool := by
  have D := unary_succ.comp (fst encUnary (encList iRowEnc))
  have search := Strict.search_time (ask := fun a => Inequality.scan (Inequality.compile a))
    D Inequality.width_time Inequality.scan_time
  exact ((length_list encIntBin).comp search).decide_eq' (const 1)

end RationalLP
