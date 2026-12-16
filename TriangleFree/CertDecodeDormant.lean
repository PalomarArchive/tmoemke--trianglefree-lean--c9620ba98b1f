-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeGate
public import TriangleFree.DecodeDormant

@[expose] public section

/-!
The second coordinate of a visit is never reused in the forward
history. A later visit there would have a varying test at a coordinate
already identically zero.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {v : Fin n} {i : Fin m}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}
    {π : Fin n → Finset (GateKey m)}

theorem Step.dormant (step : X.Step T Y r) (hs : s ∈ T.sites X.A v) :
    Position.Dormant (Y.B.f v) s.j := by
  intro U
  rw [← step.gate_project]
  exact (ParitySites.simultaneous (T.sites_pairwise X.A v) _ _ hs).2

theorem Step.away_dormant (step : X.Step T Y r) (h : Position.Dormant (X.B.f v) i) : T.away (v,i) := by
  by_contra no
  obtain ⟨s,hs,eq⟩ := step.site_of_used no
  obtain ⟨B,C,change,_⟩ := step.gate_test hs
  have off := h C
  rw [change,flip,ite_eq_left eq,h] at off
  contradiction

theorem Step.dormant_kept (step : X.Step T Y r) (h : Position.Dormant (X.B.f v) i) :
    Position.Dormant (Y.B.f v) i := by
  intro U
  rw [← step.gate_project]
  exact (T.project_outside X.A (fun _ => X.B.f v U) (v,i) (step.away_dormant h)).trans (h U)

theorem GateStack.dormant (st : X.GateStack π Y) (h : Position.Dormant (X.B.f v) i) :
    Position.Dormant (Y.B.f v) i := by
  induction st with
  | start => exact h
  | move _ _ ih => exact ih
  | push _ step _ ih => exact step.dormant_kept ih

end TriangleFree.Search.Cut
