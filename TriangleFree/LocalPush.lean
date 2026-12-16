-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalPrice

@[expose] public section

/-!
Insert one layer using just the reference words. When a surviving
mark loses its active price through absorption, transport its path
inside the current maximizing exterior. At a new pair use the cycle
turn and descend from its zero child.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {v : Fin n} {i : Fin m}
    {s : ParitySite m} {T : X.L.Round k} {r : Port n m}
    {t : Fin n → GateTrack m}

theorem Step.current_off (step : X.Step T Y r) (hs : s ∈ T.sites X.A v)
    {U} (same : Y.B.f v U = Y.A v) : (key (X.B.f v) s).2 U = false := by
  obtain ⟨_,hl,_⟩ := T.mem_sites X.A hs
  rw [← step.key_eq hs]
  change Y.B.f v U s.i = false
  rw [same]
  exact step.zero _ (T.fresh_of_left hl)

theorem Step.slot_inherits (step : X.Step T Y r)
    (clear : ∀ s ∈ T.sites X.A v, i ≠ s.i ∧ i ≠ s.j) : T.away (v,i) :=
  (step.site_dichotomy v i).resolve_right (fun ⟨s,hs,e⟩ => (not_or.mpr (clear s hs)) e)

theorem PriceTracked.step (track : X.PriceTracked t) (pos : X.Positive) (step : X.Step T Y r) :
    Y.PriceTracked (fun v => (t v).across (X.B.f v) (T.sites X.A v)) := by
  refine ⟨fun v => step.local_push (track.locally v) (track.slots v) pos,?_,
    fun v => step.marked_key (track.marked v),?_⟩
  · rintro v i ⟨p,z,h⟩
    rcases (t v).across_cases _ _ (T.sites_pairwise X.A v) h with
      ⟨s,hs,rfl,_⟩ | ⟨j,w,old,after⟩
    · exact step.site_mark hs
    rcases after with ⟨rfl,_,clear⟩ | ⟨s,hs,_,rfl,_⟩
    · exact step.old_mark_outside (track.slots _ _ ⟨_,_,old⟩) (step.slot_inherits clear)
    exact step.site_mark hs
  intro v i p z h c
  rw [step.same_score]
  rcases (t v).across_cases _ _ (T.sites_pairwise X.A v) h with
    ⟨s,hs,rfl,rfl,rfl⟩ | ⟨j,w,old,after⟩
  · obtain ⟨U,hu,hc,e⟩ := step.child_lift hs (.inl rfl) c
    exact ⟨U,hu,step.current_off hs e,hc,fun _ => e⟩
  have positive := pos _ (track.slots v j ⟨_,_,old⟩)
  rcases after with ⟨rfl,rfl,clear⟩ | ⟨s,hs,child,rfl,rfl⟩
  · by_cases zero : Y.p (v,i) = 0
    · have away := step.slot_inherits clear
      have fresh : (v,i) ∈ T.fresh := by
        by_contra no
        exact positive.ne' ((step.prices.keep _ away no).symm.trans zero)
      obtain ⟨A,peak,eq,_⟩ := X.lift
      have off : X.B.f v (A v) i = false := by
        have h0 := step.zero _ fresh
        rw [step.assignment] at h0
        rw [eq,← T.project_outside X.A X.A (v,i) away]
        exact h0
      obtain ⟨U,hU,e,hz,hc⟩ := track.choose old positive (peak v) off c
      refine ⟨U,hU,hz,hc,fun _ => ?_⟩
      rw [← step.gate_project,e,eq,step.assignment]
      rfl
    obtain ⟨U,hU,hz,hc⟩ := track.refs v _ _ _ old c
    exact ⟨U,hU,hz,hc,fun h => (zero h).elim⟩
  obtain ⟨U,hU,hz,eq⟩ := step.child_lift hs child false
  obtain ⟨V,hV,e,zero,hc⟩ := track.choose old positive hU hz c
  have same : Y.B.f v V = Y.A v := by rw [← step.gate_project,e,step.gate_project,eq]
  exact ⟨V,hV,⟨zero,step.current_off hs same⟩,hc,fun _ => same⟩

end TriangleFree.Search.Position
