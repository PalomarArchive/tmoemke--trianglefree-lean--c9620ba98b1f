-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import Mathlib.Data.List.Sublists

@[expose] public section

/-! Generating the star answers and transcript columns on a multitape Turing
machine. The layer size is fixed independently of the input. We recurse on
that size, scanning possible first positions from right to left to match the
order of `List.sublistsLen`. No power set of the input is ever generated. -/
namespace BitMatch
open Turing.MultiTapeTM ComputableInPolyTime

abbrev StarData := List ℕ × List ℕ × Bool × Bool × List ℕ
abbrev CellData := List (ℕ × StarData)
abbrev starDataEnc := encProd (encList encUnary) (encProd (encList encUnary)
  (encProd encBool (encProd encBool (encList encUnary))))
abbrev cellDataEnc := encList (encProd encUnary starDataEnc)

def bounded {α : Type} (k : ℕ) (xs : List α) : List (List α) :=
  (List.range (k + 1)).flatMap fun r => List.sublistsLen r xs

def tags : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => ((List.range 3).product (tags k)).map fun p => p.1 :: p.2

def stars (m : ℕ) : List StarData :=
  let parts := bounded 2 (List.range m)
  let flags := [false,true]
  parts.product (parts.product (flags.product (flags.product (tags 8))))

def cells (k : ℕ) (p : ℕ × ℕ) : List CellData :=
  bounded k ((List.range p.1).product (stars p.2))

section
variable {α β γ : Type} {e : γ ↪ List Bool} {a : α ↪ List Bool} {b : β ↪ List Bool}

theorem product_time {xs : γ → List α} {ys : γ → List β}
    (hx : ComputableInPolyTime xs e (encList a)) (hy : ComputableInPolyTime ys e (encList b)) :
    ComputableInPolyTime (fun z => (xs z).product (ys z)) e (encList (encProd a b)) := by
  exact flatMapWithInput (f := fun z i => (ys z).map (Prod.mk i)) hx
    (mapWithInput (f := fun z i => (z.2,i)) (hy.comp (fst _ _))
      (((snd e a).comp (fst _ _)).prod (snd _ _)))

private theorem split_layer (k : ℕ) (xs : List α) :
    List.sublistsLen (k+1) xs =
      (List.range xs.length).reverse.flatMap fun i =>
        (List.sublistsLen k (xs.drop (i+1))).map fun t => (xs.drop i).take 1 ++ t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sublistsLen_succ_cons, ih, List.length_cons, List.range_succ_eq_map,
      List.reverse_cons, ← List.map_reverse, List.flatMap_append, List.flatMap_map]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.flatMap_singleton, List.singleton_append]

theorem sublistsLen_time (a : α ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (List.sublistsLen k) (encList a) (encList (encList a)) := by
  induction k with
  | zero =>
    rw [show List.sublistsLen (α := α) 0 = fun _ => [[]] from funext List.sublistsLen_zero]
    exact const _
  | succ k ih =>
    rw [funext (split_layer (α := α) k)]
    have xs := fst (encList a) encUnary
    have i := snd (encList a) encUnary
    have m := listDropWithInput xs (unary_add.comp (i.prod (const 1)))
    have p := listTakeWithInput (listDropWithInput xs i) (const 1)
    exact flatMapWithInput (f := fun xs i =>
      (List.sublistsLen k (xs.drop (i+1))).map fun t => (xs.drop i).take 1 ++ t)
      (listReverseWithInput (range.comp (length_list a)))
      (mapWithInput (f := fun z t => (z.1.drop z.2).take 1 ++ t)
        (ih.comp m) ((listAppend a).comp ((p.comp (fst _ _)).prod (snd _ _))))

theorem bounded_time (a : α ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (bounded k) (encList a) (encList (encList a)) :=
  flatMapConst (List.range (k+1)) (f := fun xs r => List.sublistsLen r xs)
    (fun r _ => sublistsLen_time a r)
end

theorem stars_time : ComputableInPolyTime stars encUnary (encList starDataEnc) := by
  have part := (bounded_time encUnary 2).comp range
  exact product_time part (product_time part (const _))

theorem cells_time (k : ℕ) :
    ComputableInPolyTime (cells k) (encProd encUnary encUnary) (encList cellDataEnc) :=
  (bounded_time _ k).comp (product_time (range.comp (fst _ _)) (stars_time.comp (snd _ _)))

end BitMatch
