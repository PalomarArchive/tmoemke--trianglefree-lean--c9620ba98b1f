-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Cells
public import BitMatch.DenseKernel

@[expose] public section

/-!
Generate all four blocks of rows in the order of the indexed lift. Each row
puts the edge variables first, then one entry per bounded record. Only the
second block needs a decision about legality of a reported record.
-/
namespace BitMatch.Dense
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := ℕ × List (ℕ × ℕ) × List Bool
abbrev edgesEnc := encList (encProd encUnary encUnary)
abbrev src := encProd encUnary (encProd edgesEnc (encList encBool))
abbrev Screen := ℕ × List (ℕ × ℕ) × List Bool × CellData → Bool
abbrev testEnc := encProd encUnary (encProd edgesEnc (encProd (encList encBool) cellDataEnc))
abbrev Terms := List (ℚ × CellData)
abbrev termsEnc := encList (encProd encRat cellDataEnc)
abbrev forkEnc := encProd cellDataEnc (encProd encUnary encBool)
abbrev linkEnc := encProd encUnary encBool
abbrev vectorEnc := encList encRat

def cols (k : ℕ) (p : Input) := cells k (p.1, p.2.1.length)

def forks (k : ℕ) (p : Input) :=
  (cols k p).product ((List.range p.1).product [false,true])

def links (p : Input) := (List.range p.2.1.length).product [false,true]

def nonnegative (s : CellData) : Terms := [(-1,s)]

def legal (sc : Screen) (p : Input) (s : CellData) : Terms :=
  if sc (p.1,p.2.1,p.2.2,s) then [] else [(1,s)]

def marginal (k : ℕ) (p : Input) (r : CellData × ℕ × Bool) : Terms :=
  if decide (r.1.length < k) then
    (-dir r.2.2,r.1) :: (stars p.2.1.length).map fun a => (dir r.2.2,(r.2.1,a) :: r.1)
  else []

def output (p : Input) (r : ℕ × Bool) : Terms :=
  (stars p.2.1.length).map fun a =>
    (-(dir r.2 * (bit (decide (r.1 ∈ a.1)) - bit (p.2.2.getD r.1 false))),
      [((p.2.1.getD r.1 (0,0)).1,a)])

def edgeBlock (p : Input) (r : ℕ × Bool) :=
  (List.range p.2.1.length).map fun j => dir r.2 * (if decide (r.1 = j) then 1 else 0)

def pad (k : ℕ) (p : Input) (ts : Terms) :=
  List.replicate p.2.1.length (0 : ℚ) ++ tabulate (cols k p) ts

def lastRow (k : ℕ) (p : Input) (r : ℕ × Bool) :=
  edgeBlock p r ++ tabulate (cols k p) (output p r)

def build (k : ℕ) (sc : Screen) (p : Input) : List (List ℚ) :=
  (cols k p).map (fun s => pad k p (nonnegative s)) ++
    ((cols k p).map (fun s => pad k p (legal sc p s)) ++
      ((forks k p).map (fun r => pad k p (marginal k p r)) ++
        (links p).map (lastRow k p)))

theorem count_time : ComputableInPolyTime (fun p : Input => p.2.1.length) src encUnary :=
  (length_list _).comp (id' (encIn := src)).snd'.fst'

theorem cols_time (k : ℕ) : ComputableInPolyTime (cols k) src (encList cellDataEnc) :=
  (cells_time k).comp ((fst _ _).prod count_time)

theorem forks_time (k : ℕ) : ComputableInPolyTime (forks k) src (encList forkEnc) :=
  product_time (cols_time k) (product_time (range.comp (fst _ _)) (const _))

theorem links_time : ComputableInPolyTime links src (encList linkEnc) :=
  product_time (range.comp count_time) (const _)

theorem nonnegative_time : ComputableInPolyTime nonnegative cellDataEnc termsEnc :=
  (cons _).comp (((const (-1)).prod id').prod (const []))

theorem legal_time (sc : Screen) (ht : ComputableInPolyTime sc testEnc encBool) :
    ComputableInPolyTime (fun z : Input × CellData => legal sc z.1 z.2)
      (encProd src cellDataEnc) termsEnc := by
  have p := fst src cellDataEnc
  have s := snd src cellDataEnc
  have a := ht.comp (p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.prod s)))
  exact a.ite (const []) ((cons _).comp (((const 1).prod s).prod (const [])))

theorem marginal_time (k : ℕ) :
    ComputableInPolyTime (fun z : Input × CellData × ℕ × Bool => marginal k z.1 z.2)
      (encProd src forkEnc) termsEnc := by
  have r := snd src forkEnc
  have h := unary_lt.comp (((length_list _).comp r.fst').prod (const k))
  have as := stars_time.comp (count_time.comp (fst src forkEnc))
  have d := dir_time.comp r.snd'.snd'
  have head := (rat_neg' d).prod r.fst'
  have tail := mapWithInput
    (f := fun z : Input × CellData × ℕ × Bool => fun a => (dir z.2.2.2,(z.2.2.1,a) :: z.2.1))
    as ((d.comp (fst _ _)).prod ((cons _).comp
      (((r.snd'.fst'.comp (fst _ _)).prod (snd _ _)).prod (r.fst'.comp (fst _ _)))))
  exact h.ite ((cons _).comp (head.prod tail)) (const [])

theorem output_time :
    ComputableInPolyTime (fun z : Input × ℕ × Bool => output z.1 z.2)
      (encProd src linkEnc) termsEnc := by
  have r := snd src linkEnc
  have p := fst src linkEnc
  have a := snd (encProd src linkEnc) starDataEnc
  have d := dir_time.comp r.snd'
  have w := bit_time.comp (listGetDWithInput p.snd'.snd' r.fst' false)
  have read := (listGetDWithInput p.snd'.fst' r.fst' (0,0)).fst'
  have pick := bit_time.comp (decide_mem a.fst' (r.fst'.comp (fst _ _)))
  have coef := rat_neg' (rat_mul' (d.comp (fst _ _)) (rat_sub' pick (w.comp (fst _ _))))
  refine mapWithInput (f := fun z : Input × ℕ × Bool => fun a : StarData =>
    (-(dir z.2.2 * (bit (decide (z.2.1 ∈ a.1)) - bit (z.1.2.2.getD z.2.1 false))),
      [((z.1.2.1.getD z.2.1 (0,0)).1,a)])) (stars_time.comp (count_time.comp p)) ?_
  exact coef.prod ((cons _).comp (((read.comp (fst _ _)).prod a).prod (const [])))

theorem edgeBlock_time :
    ComputableInPolyTime (fun z : Input × ℕ × Bool => edgeBlock z.1 z.2)
      (encProd src linkEnc) vectorEnc := by
  have r := snd src linkEnc
  have j := snd (encProd src linkEnc) encUnary
  have eq := (r.fst'.comp (fst _ _)).decide_eq' j
  exact listTabulate (g := fun (z : Input × ℕ × Bool) i => dir z.2.2 * (if decide (z.2.1 = i) then 1 else 0))
    (count_time.comp (fst _ _))
    (rat_mul' (dir_time.comp (r.snd'.comp (fst _ _))) (eq.ite (const 1) (const 0)))

theorem pad_time (k : ℕ) {α : Type} {a : α ↪ List Bool} {ts : Input → α → Terms}
    (ht : ComputableInPolyTime (fun z : Input × α => ts z.1 z.2) (encProd src a) termsEnc) :
    ComputableInPolyTime (fun z : Input × α => pad k z.1 (ts z.1 z.2)) (encProd src a) vectorEnc :=
  listAppend' (replicate (count_time.comp (fst _ _)) (const 0))
    (tabulate_time ((cols_time k).comp (fst _ _)) ht)

theorem lastRow_time (k : ℕ) :
    ComputableInPolyTime (fun z : Input × ℕ × Bool => lastRow k z.1 z.2)
      (encProd src linkEnc) vectorEnc :=
  listAppend' edgeBlock_time (tabulate_time ((cols_time k).comp (fst _ _)) output_time)

theorem build_time (k : ℕ) (sc : Screen) (ht : ComputableInPolyTime sc testEnc encBool) :
    ComputableInPolyTime (build k sc) src (encList vectorEnc) :=
  listAppend' (mapWithInput (f := fun p s => pad k p (nonnegative s)) (cols_time k)
    (pad_time k (ts := fun _ s => nonnegative s) (nonnegative_time.comp (snd _ _))))
    (listAppend' (mapWithInput (f := fun p s => pad k p (legal sc p s)) (cols_time k)
      (pad_time k (ts := legal sc) (legal_time sc ht)))
      (listAppend' (mapWithInput (f := fun p r => pad k p (marginal k p r)) (forks_time k)
          (pad_time k (ts := marginal k) (marginal_time k)))
        (mapWithInput (f := lastRow k) links_time (lastRow_time k))))

end BitMatch.Dense
