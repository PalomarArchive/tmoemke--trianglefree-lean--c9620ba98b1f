-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Queries

@[expose] public section

/-!
Each accepted trial prepends one address. Even on ill-formed data, a
trial can increase the encoded accumulator by at most 2m+1 bits, where
m is the length of the price list. The next round stores just the
new incumbent.
-/
namespace BitMatch.Caller
open Turing.MultiTapeTM ComputableInPolyTime

abbrev pEnc := encProd planEnc encRat
abbrev bEnc := encList encBool

def addIf (x : Plan × ℚ) (Z : List ℕ) (i : ℕ) :=
  if trial x.1 x.2 (i :: Z) then i :: Z else Z
def pick (x : Plan × ℚ) : List ℕ :=
  (List.range x.1.1.length).foldl (addIf x) []
def invert (M : List Bool) (Z : List ℕ) :=
  (List.range M.length).map fun i =>
    if decide (i ∈ Z) then M.getD i false else !(M.getD i false)
def choose (P : Plan) (M : List Bool) :=
  if decide (0 < optimum P) then invert M (pick (P,optimum P)) else M

theorem choose_length (P : Plan) (M : List Bool) : (choose P M).length = M.length := by
  unfold choose
  split <;> simp [invert]

theorem addIf_time :
    ComputableInPolyTime (fun z : ((Plan × ℚ) × List ℕ) × ℕ => addIf z.1.1 z.1.2 z.2)
      (encProd (encProd pEnc zEnc) encUnary) zEnc := by
  have x := fst (encProd pEnc zEnc) encUnary
  have zs := (cons encUnary).comp ((snd _ _).prod x.snd')
  exact (trial_time.comp (x.fst'.prod zs)).ite zs x.snd'

theorem pick_time : ComputableInPolyTime pick pEnc zEnc := by
  have m := (length_list _).comp (fst planEnc encRat).fst'
  have cost := unary_add' (unary_mul' (const 2) m) (const 1)
  refine foldlWith_of_bounded_growth (encP := pEnc) (encA := encUnary) (encL := zEnc)
    (par := id) (step := addIf) (list := fun x => List.range x.1.1.length)
    (init := fun _ => []) id' (range.comp m) (const []) addIf_time cost.polyBounded ?_
  intro x Z i hi
  have h := List.mem_range.mp hi
  simp only [addIf,id_eq]
  split
  · simp only [zEnc,length_encList,List.map_cons,List.sum_cons,encUnary_apply,List.length_replicate, Function.comp_apply]
    omega
  · exact Nat.le_add_right _ _

theorem invert_time :
    ComputableInPolyTime (fun z : List Bool × List ℕ => invert z.1 z.2)
      (encProd bEnc zEnc) bEnc := by
  have M := fst bEnc zEnc
  have i := snd (encProd bEnc zEnc) encUnary
  have b := listGetDWithInput (M.comp (fst _ _)) i false
  exact listTabulate (g := fun z : List Bool × List ℕ => fun j =>
    if decide (j ∈ z.2) then z.1.getD j false else !(z.1.getD j false))
    ((length_list _).comp M)
    ((decide_mem ((snd bEnc zEnc).comp (fst _ _)) i).ite b (bool_not.comp b))

theorem choose_time :
    ComputableInPolyTime (fun z : Plan × List Bool => choose z.1 z.2)
      (encProd planEnc bEnc) bEnc := by
  have P := fst planEnc bEnc
  have M := snd planEnc bEnc
  have v := optimum_time.comp P
  have ok := rat_lt' (const 0) v
  exact ok.ite (invert_time.comp (M.prod (pick_time.comp (P.prod v)))) M

end BitMatch.Caller
