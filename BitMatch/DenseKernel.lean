-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

@[expose] public section

/-!
The stored label of an auxiliary variable is a list of vertex-answer pairs.
A row can additionally refer to a label obtained by inserting a pair at the
front. It may now contain a repetition or have a different order. Compare
the two lists as sets before charging a contribution to a column.
-/
namespace BitMatch.Dense
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} [DecidableEq α]

def same (s t : List α) : Bool :=
  (s.all fun x => decide (x ∈ t)) && (t.all fun x => decide (x ∈ s))

theorem same_iff (s t : List α) : same s t = true ↔ ∀ x, x ∈ s ↔ x ∈ t := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

def contribution (t : List α) (p : ℚ × List α) := if same p.2 t then p.1 else 0

def tabulate (cols : List (List α)) (terms : List (ℚ × List α)) : List ℚ :=
  cols.map fun t => (terms.map (contribution t)).sum

def dir (b : Bool) : ℚ := if b then -1 else 1

def bit (b : Bool) : ℚ := if b then 1 else 0

variable {γ : Type} {src : γ ↪ List Bool} {a : α ↪ List Bool}

theorem same_time {s t : γ → List α} (hs : ComputableInPolyTime s src (encList a))
    (ht : ComputableInPolyTime t src (encList a)) :
    ComputableInPolyTime (fun x => same (s x) (t x)) src encBool := by
  have st := allWithInput (test := fun x y => decide (y ∈ t x)) hs
    (decide_mem (ht.comp (fst _ _)) (snd _ _))
  have ts := allWithInput (test := fun x y => decide (y ∈ s x)) ht
    (decide_mem (hs.comp (fst _ _)) (snd _ _))
  exact bool_and.comp (st.prod ts)

theorem tabulate_time {cols : γ → List (List α)} {terms : γ → List (ℚ × List α)}
    (hc : ComputableInPolyTime cols src (encList (encList a)))
    (ht : ComputableInPolyTime terms src (encList (encProd encRat (encList a)))) :
    ComputableInPolyTime (fun x => tabulate (cols x) (terms x)) src (encList encRat) := by
  have t := snd src (encList a)
  have p := snd (encProd src (encList a)) (encProd encRat (encList a))
  refine mapWithInput (f := fun x y => ((terms x).map (contribution y)).sum) hc ?_
  exact rat_sum.comp (mapWithInput (f := fun z => contribution z.2)
    (ht.comp (fst _ _)) ((same_time p.snd' (t.comp (fst _ _))).ite p.fst' (const 0)))

theorem dir_time : ComputableInPolyTime dir encBool encRat :=
  id'.ite (const (-1)) (const 1)

theorem bit_time : ComputableInPolyTime bit encBool encRat :=
  id'.ite (const 1) (const 0)

end BitMatch.Dense
