-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Dispatch
public import BitMatch.Update
public import BitMatch.Screen

@[expose] public section

/-!
The graph, the prices, and a single task bit are the entire input.
The constant k is fixed in the program, independent of all input data.
The running-time theorem concerns all bit strings.
-/
namespace BitMatch

def step (k : ℕ) : Outer.Update := Caller.update k (Dense.build k (screen k))

theorem step_time (k : ℕ) : Outer.Timed (step k) := by
  have build := Dense.build_time k (screen k) (screen_time k)
  exact Caller.update_time k _ build

theorem step_short (k : ℕ) : Outer.Short (step k) :=
  Caller.update_short k _

def machine (k : ℕ) : List Bool → List Bool := dispatch (step k)

theorem machine_time (k : ℕ) : RationalLP.TidyPolyTime (machine k) :=
  dispatch_time (step_time k) (step_short k)

end BitMatch
