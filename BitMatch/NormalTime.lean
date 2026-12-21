-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Raw
public import BitMatch.Dense
public import BitMatch.Queries

@[expose] public section

/-! Complete the normalized system with the tight elementary inequalities
and the two opposite inequalities for unit signed mass. The elementary
rows retain their original indices. A slack row has all coefficients zero. -/
namespace BitMatch.Caller
open RationalLP Turing.MultiTapeTM ComputableInPolyTime

def axis (p : Dense.Input) (i : ℕ) : List ℚ :=
  if p.2.2.getD i false then List.replicate p.2.1.length 0 else negUnit p.2.1.length i

def meets (p : Dense.Input) (v i : ℕ) : Bool :=
  let e := p.2.1.getD i (0,0)
  decide (e.1 = v) || decide (e.2 = v)

def used (p : Dense.Input) (v : ℕ) : ℕ :=
  ((List.range p.2.1.length).filter fun i => meets p v i && p.2.2.getD i false).length

def cap (p : Dense.Input) (v : ℕ) : List ℚ :=
  if decide (used p v = 2) then
    (List.range p.2.1.length).map fun i => Dense.bit (meets p v i)
  else List.replicate p.2.1.length 0

def basic (p : Dense.Input) : List (List ℚ) :=
  (List.range p.2.1.length).map (axis p) ++ (List.range p.1).map (cap p)

def normalized (build : Dense.Input → List (List ℚ)) (p : Dense.Input) (d : ℕ) : QRows :=
  (nullRows (build p) ++ nullRows ((basic p).map fun a => pad a d)) ++
    eqRows (pad (p.2.2.map Dense.dir) d) 1

def plan (k : ℕ) (build : Dense.Input → List (List ℚ)) (x : Raw.Input × List Bool) : Plan :=
  let p : Dense.Input := (x.1.1,x.1.2.1,x.2)
  let d := (cells k (x.1.1,x.1.2.1.length)).length
  (x.1.2.2,d,normalized build p d)

private theorem axis_time :
    ComputableInPolyTime (fun z : Dense.Input × ℕ => axis z.1 z.2)
      (encProd Dense.src encUnary) vEnc := by
  have p := fst Dense.src encUnary
  have i := snd Dense.src encUnary
  have m := Dense.count_time.comp p
  exact (listGetDWithInput p.snd'.snd' i false).ite (replicate m (const 0)) (negUnit_time m i)

private theorem meets_time :
    ComputableInPolyTime (fun z : (Dense.Input × ℕ) × ℕ => meets z.1.1 z.1.2 z.2)
      (encProd (encProd Dense.src encUnary) encUnary) encBool := by
  have z := fst (encProd Dense.src encUnary) encUnary
  have e := listGetDWithInput z.fst'.snd'.fst' (snd _ _) (0,0)
  exact bool_or.comp ((e.fst'.decide_eq' z.snd').prod (e.snd'.decide_eq' z.snd'))

private theorem used_time :
    ComputableInPolyTime (fun z : Dense.Input × ℕ => used z.1 z.2)
      (encProd Dense.src encUnary) encUnary := by
  have z := fst (encProd Dense.src encUnary) encUnary
  have x := listGetDWithInput z.fst'.snd'.snd' (snd _ _) false
  exact (length_list _).comp (filterWithInput
    (test := fun z i => meets z.1 z.2 i && z.1.2.2.getD i false)
    (range.comp (Dense.count_time.comp (fst _ _))) (bool_and.comp (meets_time.prod x)))

private theorem cap_time :
    ComputableInPolyTime (fun z : Dense.Input × ℕ => cap z.1 z.2)
      (encProd Dense.src encUnary) vEnc := by
  have m := Dense.count_time.comp (fst Dense.src encUnary)
  exact (used_time.decide_eq' (const 2)).ite
    (listTabulate (g := fun z i => Dense.bit (meets z.1 z.2 i)) m (Dense.bit_time.comp meets_time))
    (replicate m (const 0))

theorem basic_time : ComputableInPolyTime basic Dense.src (encList vEnc) :=
  listAppend' (listTabulate (g := axis) Dense.count_time axis_time)
    (listTabulate (g := cap) (fst _ _) cap_time)

theorem normalized_time (build : Dense.Input → List (List ℚ))
    (h : ComputableInPolyTime build Dense.src (encList vEnc)) :
    ComputableInPolyTime (fun z : Dense.Input × ℕ => normalized build z.1 z.2)
      (encProd Dense.src encUnary) qRowsEnc := by
  have p := fst Dense.src encUnary
  have d := snd Dense.src encUnary
  have bs := mapWithInput (f := fun z a => pad a z.2) (basic_time.comp p)
    (pad_time (snd _ _) (d.comp (fst _ _)))
  exact listAppend' (listAppend' (nullRows_time.comp (h.comp p)) (nullRows_time.comp bs))
    (eqRows_time (pad_time ((ComputableInPolyTime.map Dense.dir_time).comp p.snd'.snd') d)
      (const 1))

theorem plan_time (k : ℕ) (build : Dense.Input → List (List ℚ))
    (h : ComputableInPolyTime build Dense.src (encList vEnc)) :
    ComputableInPolyTime (plan k build) (encProd Raw.inputEnc (encList encBool)) planEnc := by
  have x := fst Raw.inputEnc (encList encBool)
  have p := x.fst'.prod (x.snd'.fst'.prod (snd _ _))
  have d := (length_list _).comp ((Dense.cols_time k).comp p)
  exact x.snd'.snd'.prod (d.prod ((normalized_time build h).comp (p.prod d)))

end BitMatch.Caller
