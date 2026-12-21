-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.OuterSpec

@[expose] public section

/-! A single uniform machine. The task bit is false for a matching
and true for a 2-factor. Its running time includes decoding the input
and returning all work tapes to their initial blank state. -/
namespace BitMatch
open Turing.MultiTapeTM ComputableInPolyTime TriangleFree

def dispatch (step : Outer.Update) (s : List Bool) :=
  if s.headD false then Outer.factor step s.tail else Outer.matching step s.tail

theorem dispatch_time {step : Outer.Update} (ht : Outer.Timed step) (hs : Outer.Short step) :
    RationalLP.TidyPolyTime (dispatch step) := by
  apply RationalLP.tidy
  exact (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).ite
    ((Outer.factor_time ht hs).comp bitsTail) ((Outer.matching_time ht hs).comp bitsTail)

def instanceBits {n m : ℕ} (G : Graph n m) (w : Vec m) : List Bool :=
  Raw.pack (Outer.input G w)

def Solves (machine : List Bool → List Bool) : Prop :=
  ∀ {n m : ℕ} (G : Graph n m) (w : Vec m),
    (∃ M, machine (false :: instanceBits G w) = List.ofFn M ∧ G.Feasible M ∧
      ∀ N, G.Feasible N → value w N ≤ value w M) ∧
    ((∃ M, machine (true :: instanceBits G w) = true :: List.ofFn M ∧
      G.Factor M ∧ ∀ N, G.Factor N → value w N ≤ value w M) ∨
     (machine (true :: instanceBits G w) = [false] ∧ ¬ ∃ N, G.Factor N))

theorem dispatch_spec {step : Outer.Update} (ok : Outer.Steps step) :
    Solves (dispatch step) := by
  intro n m G w
  constructor
  · obtain ⟨M,he,hM,hbest⟩ := Outer.matching_spec ok G w
    exact ⟨M,he,(G.mem_family M).mp hM,fun N hN => hbest N ((G.mem_family N).mpr hN)⟩
  · exact Outer.factor_spec ok G w

end BitMatch
