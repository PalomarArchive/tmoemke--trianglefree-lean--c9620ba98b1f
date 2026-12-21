-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenTriangles

@[expose] public section

/-! The common neighbors of a visible edge are precisely its tips. -/
namespace BitMatch.Scan

def tipsOK (d : Input) : Bool :=
  (List.range d.1).all fun x => (List.range d.1).all fun y =>
    if adj (d,x,y) then
      decide (((List.range d.1).filter fun z => adj (d,x,z) && adj (d,y,z)).length ≤ 2)
    else true

theorem tipsOK_time : Timed tipsOK := by unfold tipsOK; sc_time adj_time

end BitMatch.Scan
