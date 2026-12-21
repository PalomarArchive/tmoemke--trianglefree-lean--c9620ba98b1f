-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenBase

@[expose] public section

/-! Reading a signed local configuration. The two ordinary stars in the
incumbent agree. Its slack flags are recomputed from its degree. A label
is retrieved by counting earlier occupied slots in each of the two rows,
including the slack slots. No enumeration of signed configurations occurs. -/
namespace BitMatch.Scan
abbrev Address := Input × Report × Bool × ℕ

def oldBit (u : Address) : Bool :=
  if decide (u.2.2.2 < u.1.2.1.length) then
    endsAt (u.1,u.2.2.2,u.2.1.1) && u.1.2.2.1.getD u.2.2.2 false
  else if decide (u.2.2.2 = u.1.2.1.length) then
    decide (deg (u.1,u.1.2.2.1,u.2.1.1) < 2)
  else
    decide (deg (u.1,u.1.2.2.1,u.2.1.1) = 0)

theorem oldBit_time : Timed oldBit := by unfold oldBit; sc_time endsAt_time deg_time

def newBit (u : Address) : Bool :=
  if decide (u.2.2.2 < u.1.2.1.length) then
    decide (u.2.2.2 ∈ side (u.2.2.1,u.2.1.2))
  else if decide (u.2.2.2 = u.1.2.1.length) then
    u.2.1.2.2.2.1
  else
    u.2.1.2.2.2.2.1

theorem newBit_time : Timed newBit := by unfold newBit; sc_time side_time

def occupied (u : Address) : Bool := oldBit u || newBit u
theorem occupied_time : Timed occupied := by unfold occupied; sc_time oldBit_time newBit_time

def key (u : Input × Bool × ℕ) : ℕ :=
  (if u.2.1 then 1 else 0) * (u.1.2.1.length + 2) + u.2.2

theorem key_time : Timed key := by unfold key; sc_time

def earlier (t : Address × Bool) : ℕ :=
  ((List.range (t.1.1.2.1.length + 2)).filter fun i =>
    occupied (t.1.1,t.1.2.1,t.2,i) &&
    decide (key (t.1.1,t.2,i) < key (t.1.1,t.1.2.2))).length

theorem earlier_time : Timed earlier := by unfold earlier; sc_time occupied_time key_time

def labelRank (u : Address) : ℕ := earlier (u,true) + earlier (u,false)

theorem labelRank_time : Timed labelRank := by unfold labelRank; sc_time earlier_time

def sign (u : Address) : ℤ :=
  if occupied u then ((u.2.1.2.2.2.2.2.getD (labelRank u) 1 : ℤ) - 1) else 0

theorem sign_time : Timed sign := by
  exact iteB occupied_time (subI (toInt (atD 1 (two (two (two (two (two (one (two now)))))))
    labelRank_time)) (hold 1)) (hold 0)

def unitSign (z : ℤ) : Bool := decide (z = 1) || decide (z = -1)
theorem unitSign_time : Timed unitSign := by unfold unitSign; sc_time

def signLocal (d : Input × Report) : Bool :=
  ([false,true].all fun b => (List.range (d.1.2.1.length + 2)).all fun i =>
    !(!decide (oldBit (d.1,d.2,b,i) = newBit (d.1,d.2,b,i))) ||
    unitSign (sign (d.1,d.2,b,i))) &&
  (([false,true].all fun b => (List.range (d.1.2.1.length + 2)).all fun i =>
    !(decide (oldBit (d.1,d.2,b,i) = newBit (d.1,d.2,b,i))) ||
    decide (sign (d.1,d.2,b,i) = 0)) &&
  (((List.range 2).all fun t =>
    decide (sign (d.1,d.2,false,d.1.2.1.length + t) = -sign (d.1,d.2,true,d.1.2.1.length + t))) &&
  ([false,true].all fun b =>
    decide (((List.range (d.1.2.1.length + 2)).map fun i => sign (d.1,d.2,b,i)).sum = 0))))

theorem signLocal_time : Timed signLocal := by
  unfold signLocal
  sc_time oldBit_time newBit_time sign_time unitSign_time

def signPairs (d : Input × Report × Report) : Bool :=
  [false,true].all fun b => (List.range d.1.2.1.length).all fun i =>
    !decide ((d.1.2.1.getD i (0,0)).1 = d.2.1.1) ||
    (!decide ((d.1.2.1.getD i (0,0)).2 = d.2.2.1) ||
    decide (sign (d.1,d.2.1,b,i) = -sign (d.1,d.2.2,b,i)))

theorem signPairs_time : Timed signPairs := by unfold signPairs; sc_time sign_time

def signed (d : Input) : Bool :=
  (d.2.2.2.all fun p => signLocal (d,p)) &&
  d.2.2.2.all fun p => d.2.2.2.all fun q => signPairs (d,p,q)

theorem signed_time : Timed signed := by unfold signed; sc_time signLocal_time signPairs_time

end BitMatch.Scan
