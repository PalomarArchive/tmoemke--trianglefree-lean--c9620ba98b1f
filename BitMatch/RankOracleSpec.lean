-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.RankOracleTime
public import BitMatch.Dispatch

@[expose] public section

/-! The two calls use the same pricing vector. The selector only changes
the feasible family and the meaning of the first output bit. -/
namespace BitMatch.Rank
open TriangleFree TriangleFree.Strong Turing.MultiTapeTM ComputableInPolyTime

def family {n m : ℕ} (G : Graph n m) (mode : Bool) : Word m → Prop :=
  if mode then G.Factor else G.Feasible

theorem askWith_spec {f : List Bool → List Bool} (hf : Solves f)
    {n m : ℕ} (G : Graph n m) (mode : Bool) (x : Vec m) (p : Fin m → ℤ) :
    QueryAnswer (family G mode) x p (askWith f mode (Outer.input G x) (List.ofFn p)) := by
  have eq :
      Raw.pack ((Outer.input G x).1,(Outer.input G x).2.1,
        (List.ofFn p).map (fun k : ℤ => (k : ℚ))) = instanceBits G (intPrices p) := by
    rw [List.map_ofFn]
    rfl
  unfold askWith
  rw [eq]
  cases mode with
  | false =>
    obtain ⟨M,he,hM,best⟩ := (hf G (intPrices p)).1
    rw [he]
    exact judge_spec (F := G.Feasible) x p hM best
  | true =>
    rcases (hf G (intPrices p)).2 with ⟨M,he,hM,best⟩ | ⟨he,empty⟩
    · rw [he]
      exact judge_spec (F := G.Factor) x p hM best
    · rw [he]
      exact emptyCut_spec (F := G.Factor) x p empty

theorem dispatch_poly {step : Outer.Update} (ht : Outer.Timed step) (hs : Outer.Short step) :
    ComputableInPolyTime (dispatch step) encBits encBits :=
  (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).ite
    ((Outer.factor_time ht hs).comp bitsTail) ((Outer.matching_time ht hs).comp bitsTail)

end BitMatch.Rank
