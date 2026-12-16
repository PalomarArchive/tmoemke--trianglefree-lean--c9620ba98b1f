-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeGate
public import TriangleFree.DecodeKeys

@[expose] public section

/-!
A certified visit has the same two defining tests as the structural
key of its site. Both inherited and newly created marks are covered.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey GateTrack)
open TriangleFree.Search.Position.GateTrack
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {v : Fin n} {B : Word m}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}
    {t : GateTrack m} {p : GateKey m}

namespace Step
variable (step : X.Step T Y r)
include step

theorem key_eq (hs : s ∈ T.sites X.A v) : X.gateKey Y v s = Position.GateTrack.key (X.B.f v) s := by
  refine Prod.ext rfl (funext fun U => ?_)
  change Y.B.f v U s.i = s.project (X.B.f v U) s.i
  rw [← step.gate_project,Layout.Round.proj,
    (ParitySites.simultaneous (T.sites_pairwise X.A v) _ _ hs).1,s.mark]

theorem keys_add (t : GateTrack m) (v : Fin n) (p : GateKey m) :
    p ∈ (t.across (X.B.f v) (T.sites X.A v)).keys ↔
      p ∈ t.keys ∨ ∃ s ∈ T.sites X.A v, p = X.gateKey Y v s := by
  rw [Position.GateTrack.mem_keys,Position.GateTrack.mem_keys,Position.GateTrack.across_has _ _ _ (T.sites_pairwise X.A v)]
  exact or_congr_right ⟨fun ⟨s,h,e⟩ => ⟨s,h,e.trans (step.key_eq h).symm⟩,
    fun ⟨s,h,e⟩ => ⟨s,h,e.trans (step.key_eq h)⟩⟩

theorem marked_key (prev : ∀ i, X.L.marked (v,i) → ∃ p ∈ t.keys, p.2 = fun B => X.B.f v B i)
    (i) (hi : Y.L.marked (v,i)) :
    ∃ p ∈ (t.across (X.B.f v) (T.sites X.A v)).keys, p.2 = fun B => Y.B.f v B i := by
  have inherited (old : X.L.marked (v,i)) (away : T.away (v,i)) :
      ∃ p ∈ (t.across (X.B.f v) (T.sites X.A v)).keys, p.2 = fun B => Y.B.f v B i := by
    obtain ⟨p,hp,e⟩ := prev i old
    refine ⟨p,(step.keys_add _ _ _).mpr (.inl hp),?_⟩
    rw [e]
    funext B
    rw [← step.gate_project]
    exact (T.project_outside X.A (fun _ => X.B.f v B) (v,i) away).symm
  obtain ⟨g,hg,h⟩ := hi
  rw [step.layout] at hg
  rcases (T.mem_next step.pos).mp hg with rfl | old
  · obtain ⟨a,ha⟩ := T.mem_fresh.mp h
    cases visit : T.visit a with
    | none =>
      obtain ⟨p,_,l,_⟩ := T.real a visit
      rw [T.group_real l,Finset.mem_singleton] at ha
      subst p
      have used : ¬T.away (v,i) := fun h => (h a).1 l.symm
      obtain ⟨s,hs,rfl | rfl⟩ := step.site_of_used used
      · exact ⟨_,(step.keys_add _ _ _).mpr (.inr ⟨s,hs,rfl⟩),rfl⟩
      obtain ⟨b,_,h',_⟩ := T.mem_sites X.A hs
      exact (T.C.separate a b (l.trans h'.symm)).elim
    | some j =>
      rw [T.group_center visit] at ha
      obtain ⟨mem,away⟩ := Finset.mem_filter.mp ha
      exact inherited ⟨j,(T.center a j visit).1,mem⟩ away
  exact inherited ⟨g,(T.mem_untouched.mp old).1,h⟩ (T.untouched_away old h)

end Step
end TriangleFree.Search.Cut
