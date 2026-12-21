-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenBase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

/-! Scan both colours by edge index. Every triangle is represented by its
increasing list of vertices. Deduplication removes the six
permutations before the component search, so each seed is tried once. -/
namespace BitMatch.Scan

def colour (p : Input × Bool × ℕ × ℕ) : Bool :=
  (List.range p.1.2.1.length).any fun i =>
    (if p.2.1 then readN (p.1,i) else p.1.2.2.1.getD i false) &&
      (decide (p.1.2.1.getD i (0,0) = (p.2.2.1,p.2.2.2)) ||
       decide (p.1.2.1.getD i (0,0) = (p.2.2.2,p.2.2.1)))

theorem colour_time : Timed colour := by unfold colour; sc_time readN_time

def adj (p : Input × ℕ × ℕ) : Bool :=
  colour (p.1,false,p.2) || colour (p.1,true,p.2)

theorem adj_time : Timed adj := by unfold adj; sc_time colour_time

def isTri (p : Input × ℕ × ℕ × ℕ) : Bool :=
  !(decide (p.2.1 = p.2.2.1)) && (!(decide (p.2.1 = p.2.2.2)) &&
  (!(decide (p.2.2.1 = p.2.2.2)) && (adj (p.1,p.2.1,p.2.2.1) &&
  (adj (p.1,p.2.1,p.2.2.2) && adj (p.1,p.2.2.1,p.2.2.2)))))

theorem isTri_time : Timed isTri := by unfold isTri; sc_time adj_time

def triList (p : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  (List.range p.1).filter fun i => decide (i = p.2.1) ||
    (decide (i = p.2.2.1) || decide (i = p.2.2.2))

theorem triList_time : Timed triList := by unfold triList; sc_time

def triCandidates (d : Input) : List (List ℕ) :=
  (List.range d.1).flatMap fun x => (List.range d.1).flatMap fun y =>
    ((List.range d.1).filter fun z => isTri (d,x,y,z)).map fun z => triList (d.1,x,y,z)

theorem triCandidates_time : Timed triCandidates := by
  unfold triCandidates
  sc_time isTri_time triList_time

def triangles (d : Input) : List (List ℕ) := (triCandidates d).dedup

theorem triangles_time : Timed triangles :=
  Turing.MultiTapeTM.ComputableInPolyTime.dedup triCandidates_time

def overlap (p : List ℕ × List ℕ) : ℕ :=
  (p.1.filter fun i => decide (i ∈ p.2)).length

theorem overlap_time : Timed overlap := by unfold overlap; sc_time

end BitMatch.Scan
