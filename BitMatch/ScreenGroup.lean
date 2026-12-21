-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenReach
public import BitMatch.ScreenSign

@[expose] public section

/-! Scan the supplied reports for each vertex of each covered component.
The aggregate test uses binary signed sums, including the sum over all
reports at a vertex when the input transcript is incoherent. -/
namespace BitMatch.Scan

def reportSum (p : GroupData × Report) : ℤ :=
  ((List.range p.1.1.2.1.length).map fun i =>
    if linked (p.1.2.1,p.1.1.2.1.getD i (0,0))
    then sign (p.1.1,p.2,false,i) else 0).sum

theorem reportSum_time : Timed reportSum := by
  unfold reportSum
  sc_time linked_time sign_time

def vertexSum (p : GroupData × ℕ) : ℤ :=
  (p.1.1.2.2.2.map fun a =>
    if decide (a.1 = p.2) then reportSum (p.1,a) else 0).sum

theorem vertexSum_time : Timed vertexSum := by unfold vertexSum; sc_time reportSum_time

def balance (p : Bool × ℤ) : Bool :=
  if p.1 then decide (p.2 = 1) || decide (p.2 = -1) else decide (p.2 = 0)

theorem balance_time : Timed balance := by unfold balance; sc_time

/-- Reject an oversized component before checking whether it is covered. -/
def groupOK (p : GroupData) : Bool :=
  decide (p.2.2.length ≤ 13) &&
  if p.2.2.all fun x => queried (p.1,x) then
    decide ((p.2.2.filter fun x => oddDeg (p,x)).length ≤ 2) &&
    ((p.2.2.all fun x => balance (oddDeg (p,x),vertexSum (p,x))) &&
    decide ((p.2.2.map fun x => vertexSum (p,x)).sum = 0))
  else true

theorem groupOK_time : Timed groupOK := by
  unfold groupOK
  sc_time queried_time oddDeg_time balance_time vertexSum_time

def seedOK (p : Input × TriTable) : Bool :=
  groupOK (p.1,p.2,componentList (p.1.1,p.2))

theorem seedOK_time : Timed seedOK := by unfold seedOK; sc_time groupOK_time componentList_time

def scanGroups (p : Input × TriTable) : Bool :=
  p.2.all fun a => seedOK (p.1,reach 38 (p.2,a))

theorem scanGroups_time : Timed scanGroups := by
  unfold scanGroups
  sc_time seedOK_time (reach_time 38)

def groups (d : Input) : Bool := scanGroups (d,triangles d)

theorem groups_time : Timed groups := scanGroups_time.comp (pair now triangles_time)

end BitMatch.Scan
