-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathGrow
public import TriangleFree.PathTrack
public import TriangleFree.LocalMany

@[expose] public section

/-!
Preservation for a whole round, including gates visited many times.
Each old path meets at most one new pair in this round.
-/
namespace TriangleFree.Search.Position.GateTrack.Paths
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {v : Fin n} {t : GateTrack m}
    {T : X.L.Round k} {r : Port n m}

private theorem off_iff (step : X.Step T Y r) {s} (hs : s ∈ T.sites X.A v) (U) :
    Y.output (v,s.i) U = 0 ↔ (key (X.B.f v) s).2 U = false := by
  have eq : (key (X.B.f v) s).2 U = Y.B.f v U s.i := by
    rw [step.sites]
    change s.project (X.B.f v U) s.i = ParitySites.project (T.sites X.A v) (X.B.f v U) s.i
    rw [s.mark,(ParitySites.simultaneous (T.sites_pairwise X.A v) _ _ hs).1]
  rw [eq]
  change ((if Y.B.f v U s.i then (1:ZMod 2) else 0) = 0) ↔ _
  cases Y.B.f v U s.i <;> decide

theorem step (h : t.Paths X v) (pos : X.Positive) (step : X.Step T Y r) :
    (t.across (X.B.f v) (T.sites X.A v)).Paths Y v := by
  intro i p z tracked
  rcases t.across_cases _ _ (T.sites_pairwise X.A v) tracked with
    ⟨s,hs,rfl,rfl,rfl⟩ | ⟨j,w,old,after⟩
  · refine ⟨0,_,step.first_path hs,step.path_birth hs (.inl rfl),?_⟩
    intro U
    exact ⟨fun hz _ => (off_iff step hs U).mpr hz,fun hz => (off_iff step hs U).mp (hz 0)⟩
  obtain ⟨l,out,path,start,hz⟩ := h j p w old
  rcases after with ⟨rfl,rfl,off⟩ | ⟨s,hs,child,rfl,rfl⟩
  · have away := (step.site_dichotomy v i).resolve_right
      (fun ⟨s,hs,eq⟩ => (not_or.mpr (off _ hs)) eq)
    exact ⟨l,out,step.unchanged_path path pos away,
      step.path_survives path.model start.refs pos away,hz⟩
  refine ⟨l+1,_,step.extend_path path pos hs child,
    step.path_extends path.model start.refs pos hs child,?_⟩
  intro U
  constructor
  · rintro ⟨hw,hq⟩ u
    rcases path_slots u with rfl | ⟨e,rfl⟩
    · rw [Y.over_last]
      exact (off_iff step hs U).mpr hq
    rw [Y.over_old]
    exact (hz U).mp hw e
  intro hall
  constructor
  · refine (hz U).mpr fun e => ?_
    rw [← Y.over_old (v,s.i) out e U]
    exact hall e.castSucc
  refine (off_iff step hs U).mp ?_
  rw [← Y.over_last (v,s.i) out U]
  exact hall (Fin.last (l+1))

end TriangleFree.Search.Position.GateTrack.Paths
