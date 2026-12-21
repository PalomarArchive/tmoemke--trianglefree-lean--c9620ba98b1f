-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenTriangles

@[expose] public section

/-! Thirty-eight rounds of triangle adjacency. A round filters the original
table using the preceding table. A final vertex scan removes repetitions
before the degree and signed-sum computations. -/
namespace BitMatch.Scan

abbrev TriTable := List (List ℕ)

def expandTable (p : TriTable × TriTable) : TriTable :=
  p.1.filter fun b => p.2.any fun c => decide (2 ≤ overlap (c,b))

theorem expandTable_time : Timed expandTable := by unfold expandTable; sc_time overlap_time

def reach : ℕ → TriTable × List ℕ → TriTable
  | 0, p => p.1.filter fun b => decide (b = p.2)
  | k+1, p => expandTable (p.1,reach k p)

theorem reach_time (k : ℕ) : Timed (reach k) := by
  induction k with
  | zero =>
    change Timed (fun p : TriTable × List ℕ => p.1.filter fun b => decide (b = p.2))
    sc_time
  | succ k ih => exact expandTable_time.comp (pair (one now) ih)

def componentList (p : ℕ × TriTable) : List ℕ :=
  (List.range p.1).filter fun x => p.2.any fun b => decide (x ∈ b)

theorem componentList_time : Timed componentList := by unfold componentList; sc_time

def linked (p : TriTable × ℕ × ℕ) : Bool :=
  !(decide (p.2.1 = p.2.2)) &&
    p.1.any fun b => decide (p.2.1 ∈ b) && decide (p.2.2 ∈ b)

theorem linked_time : Timed linked := by unfold linked; sc_time

abbrev GroupData := Input × TriTable × List ℕ

def colourDegree (p : GroupData × Bool × ℕ) : ℕ :=
  (p.1.2.2.filter fun y => linked (p.1.2.1,p.2.2,y) &&
    colour (p.1.1,p.2.1,p.2.2,y)).length

theorem colourDegree_time : Timed colourDegree := by
  unfold colourDegree
  sc_time linked_time colour_time

def oddDeg (p : GroupData × ℕ) : Bool :=
  decide ((colourDegree (p.1,false,p.2) + colourDegree (p.1,true,p.2)) % 2 = 1)

theorem oddDeg_time : Timed oddDeg := by unfold oddDeg; sc_time colourDegree_time

end BitMatch.Scan
