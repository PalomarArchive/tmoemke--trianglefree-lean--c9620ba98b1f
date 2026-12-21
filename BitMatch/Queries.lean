-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RatRows
public import BitMatch.SearchRecover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

@[expose] public section

/-!
The stored problem consists of the original prices, the number of auxiliary
coordinates, and the normalized inequalities. Testing a lower threshold
requires one extra row. A coordinate trial fixes the optimum and sets the
selected coordinates to zero. No solution of a feasibility test is read.
-/
namespace BitMatch.Caller
open RationalLP Turing.MultiTapeTM ComputableInPolyTime

abbrev Plan := List ℚ × ℕ × QRows
abbrev vEnc := encList encRat
abbrev planEnc := encProd vEnc (encProd encUnary qRowsEnc)
abbrev zEnc := encList encUnary

def pad (a : List ℚ) (d : ℕ) := a ++ List.replicate d (0 : ℚ)
def obj (P : Plan) := pad P.1 P.2.1
def eqRows (a : List ℚ) (b : ℚ) : QRows := [(a,b),(a.map Neg.neg,-b)]
def negUnit (m i : ℕ) : List ℚ :=
  (List.range m).map fun j => if decide (j = i) then -1 else 0
def fixVec (P : Plan) (Z : List ℕ) (i : ℕ) : List ℚ :=
  pad (if decide (i ∈ Z) then negUnit P.1.length i else List.replicate P.1.length 0) P.2.1
def nullRows (vs : List (List ℚ)) : QRows := vs.map fun a => (a,0)
def fixRows (P : Plan) (Z : List ℕ) : QRows :=
  let vs := (List.range P.1.length).map (fixVec P Z)
  nullRows vs ++ nullRows (vs.map fun a => a.map Neg.neg)
def threshold (P : Plan) (t : ℚ) : Bool :=
  qfeas ((obj P).length, ((obj P).map Neg.neg,-t) :: P.2.2)
def optimum (P : Plan) : ℚ := gridRecover P.1 (threshold P)
def trial (P : Plan) (v : ℚ) (Z : List ℕ) : Bool :=
  qfeas ((obj P).length, P.2.2 ++ (eqRows (obj P) v ++ fixRows P Z))

variable {α : Type} {e : α ↪ List Bool}
theorem pad_time {a : α → List ℚ} {d : α → ℕ}
    (ha : ComputableInPolyTime a e vEnc) (hd : ComputableInPolyTime d e encUnary) :
    ComputableInPolyTime (fun x => pad (a x) (d x)) e vEnc :=
  listAppend' ha (replicate hd (const 0))

theorem obj_time : ComputableInPolyTime obj planEnc vEnc :=
  pad_time (fst _ _) (snd _ _).fst'

theorem eqRows_time {a : α → List ℚ} {b : α → ℚ}
    (ha : ComputableInPolyTime a e vEnc) (hb : ComputableInPolyTime b e encRat) :
    ComputableInPolyTime (fun x => eqRows (a x) (b x)) e qRowsEnc :=
  (cons _).comp ((ha.prod hb).prod ((cons _).comp
    ((((ComputableInPolyTime.map rat_neg).comp ha).prod (rat_neg.comp hb)).prod (const []))))

theorem negUnit_time {m i : α → ℕ} (hm : ComputableInPolyTime m e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => negUnit (m x) (i x)) e vEnc :=
  listTabulate (g := fun x j => if decide (j = i x) then (-1:ℚ) else 0) hm
    (((snd e encUnary).decide_eq' (hi.comp (fst _ _))).ite (const (-1)) (const 0))

theorem nullRows_time : ComputableInPolyTime nullRows (encList vEnc) qRowsEnc :=
  ComputableInPolyTime.map (id'.prod (const 0))

theorem fixRows_time :
    ComputableInPolyTime (fun z : Plan × List ℕ => fixRows z.1 z.2)
      (encProd planEnc zEnc) qRowsEnc := by
  have P := fst planEnc zEnc
  have i := snd (encProd planEnc zEnc) encUnary
  have m := (length_list _).comp P.fst'
  have n := m.comp (fst _ encUnary)
  have vs := listTabulate (g := fun z : Plan × List ℕ => fixVec z.1 z.2) m
    (pad_time ((decide_mem ((snd planEnc zEnc).comp (fst _ _)) i).ite
      (negUnit_time n i) (replicate n (const 0))) (P.snd'.fst'.comp (fst _ _)))
  exact listAppend' (nullRows_time.comp vs) (nullRows_time.comp
    ((ComputableInPolyTime.map (ComputableInPolyTime.map rat_neg)).comp vs))

theorem threshold_time :
    ComputableInPolyTime (fun z : Plan × ℚ => threshold z.1 z.2)
      (encProd planEnc encRat) encBool := by
  have P := fst planEnc encRat
  have o := obj_time.comp P
  exact qfeas_time.comp (((length_list _).comp o).prod ((cons _).comp
    ((((ComputableInPolyTime.map rat_neg).comp o).prod
      (rat_neg.comp (snd _ _))).prod P.snd'.snd')))

theorem optimum_time : ComputableInPolyTime optimum planEnc encRat :=
  gridRecover_time (test := threshold) (fst _ _) threshold_time

theorem trial_time :
    ComputableInPolyTime (fun z : (Plan × ℚ) × List ℕ => trial z.1.1 z.1.2 z.2)
      (encProd (encProd planEnc encRat) zEnc) encBool := by
  have x := fst (encProd planEnc encRat) zEnc
  have o := obj_time.comp x.fst'
  exact qfeas_time.comp (((length_list _).comp o).prod (listAppend' x.fst'.snd'.snd'
    (listAppend' (eqRows_time o x.snd') (fixRows_time.comp (x.fst'.prod (snd _ _))))))

end BitMatch.Caller
