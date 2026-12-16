-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DecodeGate
public import TriangleFree.PathAcross

@[expose] public section

/-!
Each tracked path has a bottom key. Keys persist through every later
step, including absorption, and a zero witness for a path reads zero
at its bottom. This holds also at the endpoint of a price segment.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {v : Fin n} {B : Word m}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}
    {t : GateTrack m} {p : GateKey m}

namespace GateTrack

noncomputable def keys (t : GateTrack m) : Finset (GateKey m) :=
  Finset.univ.filter t.Has

theorem mem_keys : p ∈ t.keys ↔ t.Has p := by simp [keys]

def Bottom (t : GateTrack m) := ∀ i p z, t i p z → ∀ A, z A → p.2 A = false

theorem Bottom.across (h : t.Bottom) (f : Word m → Word m) (L : List (ParitySite m))
    (pair : L.Pairwise ParitySite.Apart) : (t.across f L).Bottom := by
  intro i p z tracked A zero
  rcases t.across_cases _ _ pair tracked with ⟨_,_,_,_,rfl⟩ | ⟨j,w,old,after⟩
  · exact zero
  apply h _ _ _ old
  rcases after with ⟨_,rfl,_⟩ | ⟨_,_,_,_,rfl⟩
  · exact zero
  exact zero.1

theorem Paths.marked (h : t.Paths X v) (i : Fin m) (hi : t.atSlot i) :
    X.L.marked (v,i) := by
  obtain ⟨p,z,ok⟩ := hi
  obtain ⟨_,_,path,_⟩ := h i p z ok
  exact path.mark

theorem Paths.endpoint (h : t.Paths X v) (bottom : t.Bottom) {d l} (seg : X.LiveSegment d l)
    (hp : p ∈ t.keys) :
    ∃ U, MaxWord (D v) ((X.refresh (seg.keep l seg.positive.le le_rfl)).paid v) U ∧ p.2 U = false := by
  obtain ⟨i,z,ok⟩ := mem_keys.mp hp
  obtain ⟨_,out,path,start,eq⟩ := h i p z ok
  obtain ⟨U,hu,hz,_⟩ := seg.path_refs path.model start l seg.positive.le le_rfl 0 false
  exact ⟨U,hu,bottom _ _ _ ok _ ((eq U).mpr (fun a => hz a (Fin.zero_le a)))⟩

end GateTrack

namespace Step
variable (step : X.Step T Y r)
include step

theorem key_eq (hs : s ∈ T.sites X.A v) : X.gateKey Y v s = GateTrack.key (X.B.f v) s := by
  refine Prod.ext rfl (funext fun U => ?_)
  change Y.B.f v U s.i = s.project (X.B.f v U) s.i
  rw [← step.gate_project,Layout.Round.proj,
    (ParitySites.simultaneous (T.sites_pairwise X.A v) _ _ hs).1,s.mark]

theorem keys_add (t : GateTrack m) (v : Fin n) (p : GateKey m) :
    p ∈ (t.across (X.B.f v) (T.sites X.A v)).keys ↔
      p ∈ t.keys ∨ ∃ s ∈ T.sites X.A v, p = X.gateKey Y v s := by
  rw [GateTrack.mem_keys,GateTrack.mem_keys,GateTrack.across_has _ _ _ (T.sites_pairwise X.A v)]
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
end TriangleFree.Search.Position
