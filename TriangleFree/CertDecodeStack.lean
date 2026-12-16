-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeFree
public import TriangleFree.CertRecoverStack

@[expose] public section

/-!
The singleton condition at the cut supplies the row of this step.
Every later row is already tight in the input to recovery. Thus the
local decoder applies, and the recovered assignment keeps every
later row and the whole terminal projection.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey ones ones_eq_one)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Cut W D K} {T : X.L.Round k} {r : Port n m}
    {π : Fin n → Finset (GateKey m)}

theorem Step.decode (step : X.Step T Y r)
    (keys : ∀ v, ∀ s ∈ T.sites X.A v, X.gateKey Y v s ∈ π v)
    (tail : Y.GateStack π Z) (ex : ∀ v, Z.GateExposure v (π v)) :
    X.Reversible T Y Z := by
  intro A recov v B top eq s hs zero
  have rows (h) (hh : h ∈ Z.H) (old : h ∉ X.H) : ones A h = 1 := by
    by_cases new : h ∈ Y.H
    · rw [step.row] at new
      have label : h = T.fresh.image Y.B.frame.lab := by
        rw [step.labels]
        exact (Finset.mem_insert.mp new).resolve_right old
      rw [label,ones_eq_one]
      exact Y.B.frame.live_one step.fresh_group (recov.single _ step.fresh_group)
    exact recov.rows h hh new
  exact step.decode_gate (keys v) (tail.single A recov.rows eq)
    (step.single_of_rows tail rows eq) (ex v) top hs (by rw [eq,zero])

theorem GateStack.decode_before (path : P.GateStack π X) (tail : X.GateStack π Z)
    (ex : ∀ v, Z.GateExposure v (π v)) : ∃ i, P.ReversibleStack Z X i := by
  induction path with
  | start => exact ⟨0,.start⟩
  | @move _ _ _ Y _ act ih =>
    have link : Y.GateStack π (Y.refresh act) := .move .start act
    obtain ⟨i,st⟩ := ih (link.append tail)
    exact ⟨i,.move st act⟩
  | @push _ Y V R _ _ step keys ih =>
    have link : Y.GateStack π V := .push .start step keys
    obtain ⟨i,st⟩ := ih (link.append tail)
    exact ⟨i+1,.push st step (step.decode keys tail ex)⟩

theorem GateStack.decode (path : P.GateStack π Z) (ex : ∀ v, Z.GateExposure v (π v)) :
    ∃ i, P.ReversibleStack Z Z i := path.decode_before .start ex

end TriangleFree.Search.Cut
