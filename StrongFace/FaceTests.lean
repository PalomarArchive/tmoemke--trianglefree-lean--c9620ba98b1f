-- SPDX-License-Identifier: Apache-2.0
module

import StrongFace.FaceMain
meta import StrongFace.FaceMain

/-!
Run the integer controller on small explicit families. The enumeration
oracle breaks ties by list order. Independent pairwise comparisons check
the entire optimal family, including ties.
-/
namespace StrongFace.Tests
variable {m : ℕ}

private def pick (p x y : Z m) : Z m := if p ⬝ᵥ x < p ⬝ᵥ y then y else x

private def maximize (xs : List (Z m)) (p : Z m) : Z m :=
  match xs with
  | [] => 0
  | x :: ys => ys.foldl (pick (freeze p)) x

private theorem correct (x : Z m) (xs : List (Z m)) :
    Correct {y | y ∈ x :: xs} (maximize (x :: xs)) := by
  intro p
  simp only [maximize, freeze_eq, face, Set.mem_ofPred_eq]
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have h := ih (pick p x y)
    simp only [List.mem_cons, List.foldl_cons, pick] at h ⊢
    split <;> grind

private def winners (xs : List (Z m)) (p : Z m) : List Bool :=
  let p := freeze p
  xs.map fun x => xs.all fun y => decide (p ⬝ᵥ y ≤ p ⬝ᵥ x)

private def check (xs : List (Z m)) (w : Z m) (count : ℕ) : Bool :=
  let b := freeze <| exposeWith (maximize xs) (fun d => decide (0 ≤ w ⬝ᵥ d))
  let expected := winners xs w
  expected.count true == count && winners xs b == expected

private def masks (m stop : ℕ) : List (Z m) :=
  (List.range stop).map fun k i => if k.testBit i.val then 1 else 0

-- No edges, and a zero price vector making every triangle-free set optimal.
#guard check (masks 0 1) 0 1
#guard check (masks 3 7) 0 7

-- A triangle admits all masks except 111. Three distinct pairs tie.
#guard check (masks 3 7) ![1, 1, 1] 3

-- Clear denominators in (1, -2^(-1024)). Initially the second price
-- rounds to zero. Reverse order favors the pair in that tie. A pivot
-- and a second pass must isolate the singleton of true maximum value.
#guard check (masks 2 4).reverse ![2^1024, -1] 1

-- Every subset of the four-cycle is feasible, so its oracle is coordinatewise.
-- One negative edge leaves eight optimal words, all omitting that edge.
private def square : Bool :=
  let xs := masks 4 16
  let O : Z 4 → Z 4 := fun p i => if 0 < p i then 1 else 0
  let b := freeze <| exposeWith O (fun d => decide (d 2 ≤ 0))
  let expected := winners xs ![0, 0, -1, 0]
  expected.count true == 8 && winners xs b == expected

#guard square

end StrongFace.Tests
