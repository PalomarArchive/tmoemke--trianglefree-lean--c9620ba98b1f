-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenTime
public import BitMatch.Cells

@[expose] public section

/-! Indexed graph tables and consistency checks on the two proposed stars.
A report consists of a vertex address followed by the answer at that vertex.
All lookups are total on arbitrary inputs. -/
namespace BitMatch.Scan

abbrev Input := ℕ × List (ℕ × ℕ) × List Bool × CellData
abbrev Report := ℕ × StarData

def readN (p : Input × ℕ) : Bool :=
  p.1.2.2.2.any fun a => decide (p.2 ∈ a.2.1)

theorem readN_time : Timed readN := by unfold readN; sc_time

def queried (p : Input × ℕ) : Bool :=
  p.1.2.2.2.any fun a => decide (a.1 = p.2)

theorem queried_time : Timed queried := by unfold queried; sc_time

def endsAt (p : Input × ℕ × ℕ) : Bool :=
  decide ((p.1.2.1.getD p.2.1 (0,0)).1 = p.2.2) ||
  decide ((p.1.2.1.getD p.2.1 (0,0)).2 = p.2.2)

theorem endsAt_time : Timed endsAt := by unfold endsAt; sc_time

def deg (p : Input × List Bool × ℕ) : ℕ :=
  ((List.range p.1.2.1.length).filter fun i =>
    endsAt (p.1,i,p.2.2) && p.2.1.getD i false).length

theorem deg_time : Timed deg := by unfold deg; sc_time endsAt_time

def triple (p : Input × ℕ × ℕ × ℕ) : Bool :=
  decide ((p.1.2.1.getD p.2.1 (0,0)).1 = (p.1.2.1.getD p.2.2.1 (0,0)).1) &&
  decide ((p.1.2.1.getD p.2.1 (0,0)).2 = (p.1.2.1.getD p.2.2.2 (0,0)).1) &&
  decide ((p.1.2.1.getD p.2.2.1 (0,0)).2 = (p.1.2.1.getD p.2.2.2 (0,0)).2)

theorem triple_time : Timed triple := by unfold triple; sc_time

def coherent (d : Input) : Bool :=
  d.2.2.2.all fun p => d.2.2.2.all fun q => !(decide (p.1 = q.1)) || decide (p.2 = q.2)

theorem coherent_time : Timed coherent := by unfold coherent; sc_time

def side (u : Bool × StarData) : List ℕ := if u.1 then u.2.2.1 else u.2.1
theorem side_time : Timed side := by unfold side; sc_time

def localStar (d : Input × Bool) : Bool :=
  d.1.2.2.2.all fun p =>
    decide ((side (d.2,p.2)).length +
      ((if p.2.2.2.1 then 1 else 0) + (if p.2.2.2.2.1 then 1 else 0)) = 2) &&
    (side (d.2,p.2)).all fun i => endsAt (d.1,i,p.1)

theorem localStar_time : Timed localStar := by unfold localStar; sc_time side_time endsAt_time

def agreeStar (d : Input × Bool) : Bool :=
  d.1.2.2.2.all fun p => d.1.2.2.2.all fun q =>
  (List.range d.1.2.1.length).all fun i =>
    !(decide ((d.1.2.1.getD i (0,0)).1 = p.1) &&
      decide ((d.1.2.1.getD i (0,0)).2 = q.1)) ||
    decide (decide (i ∈ side (d.2,p.2)) = decide (i ∈ side (d.2,q.2)))

theorem agreeStar_time : Timed agreeStar := by unfold agreeStar; sc_time side_time

def freeStar (d : Input × Bool) : Bool :=
  d.1.2.2.2.all fun p => d.1.2.2.2.all fun q => d.1.2.2.2.all fun r =>
  (side (d.2,p.2)).all fun i => (side (d.2,q.2)).all fun j => (side (d.2,r.2)).all fun k =>
  !(triple (d.1,i,j,k))

theorem freeStar_time : Timed freeStar := by unfold freeStar; sc_time side_time triple_time

def testSide (d : Input × Bool) : Bool := localStar d && agreeStar d && freeStar d
theorem testSide_time : Timed testSide := by
  unfold testSide
  sc_time localStar_time agreeStar_time freeStar_time

def base (d : Input) : Bool := coherent d && (testSide (d,false) && testSide (d,true))
theorem base_time : Timed base := by unfold base; sc_time coherent_time testSide_time

end BitMatch.Scan
