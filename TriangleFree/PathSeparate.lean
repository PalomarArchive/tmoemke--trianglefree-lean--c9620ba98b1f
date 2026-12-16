-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathFreeze
public import TriangleFree.LocalBirth

@[expose] public section

/-!
For any current port either the entire simultaneous projection misses
it, or exactly one of the visited sites consumes it. In the latter
case put this projection last.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m h k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {v : Fin n} {i : Fin m}
    {out : Word m → Fin (h+1) → ZMod 2} {ori : Word m → Bool} {l : Fin (h+1)}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}

theorem separate_site {L : List (ParitySite m)} (pair : L.Pairwise ParitySite.Apart)
    (hs : s ∈ L) :
    ∃ R : List (ParitySite m), R.Pairwise ParitySite.Apart ∧
      (∀ t ∈ R, t ∈ L ∧ s.Apart t) ∧
      ∀ U, ParitySites.project L U = s.project (ParitySites.project R U) := by
  induction L with
  | nil => simp at hs
  | cons t L ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp hs with eq | hs
    · subst t
      refine ⟨L,tail,fun u hu => ⟨List.mem_cons_of_mem _ hu,front u hu⟩,?_⟩
      clear hs ih pair tail
      induction L with
      | nil => exact fun _ => rfl
      | cons q R rec =>
        intro U
        have rest := rec (fun w hw => front w (List.mem_cons_of_mem q hw))
        simp only [ParitySites.project,Function.comp_apply]
        rw [← s.commute q (front _ (by simp))]
        exact rest _
    obtain ⟨R,pr,sub,eq⟩ := ih tail hs
    obtain ⟨a,b,c,d⟩ := front s hs
    refine ⟨t::R,List.pairwise_cons.mpr ⟨fun u hu => front _ (sub u hu).1,pr⟩,?_,
      fun U => eq (t.project U)⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨by simp,a.symm,c.symm,b.symm,d.symm⟩
    exact ⟨List.mem_cons_of_mem _ (sub _ hu).1,(sub _ hu).2⟩

theorem Step.site_dichotomy (step : X.Step T Y r) (v : Fin n) (i : Fin m) :
    T.away (v,i) ∨ ∃ s ∈ T.sites X.A v, i = s.i ∨ i = s.j := by
  by_cases away : T.away (v,i)
  · exact .inl away
  right
  unfold Layout.Round.away Layout.Round.off at away
  push Not at away
  obtain ⟨j,hj⟩ := away
  cases h : T.visit j with
  | some g =>
    obtain ⟨_,_,_,_,_,hl,hr⟩ := T.center j g h
    simp [hl,hr] at hj
  | none =>
    obtain ⟨⟨w,a⟩,⟨z,b⟩,hl,hr⟩ := T.real j h
    have same : w = z := step.allowed.gate j _ _ hl hr
    subst z
    have base : v = w := by
      by_cases eq : v = w
      · exact eq
      simp [hl,hr,eq] at hj
    subst w
    let u : T.AtVisit v := ⟨j,(a,b),hl,hr⟩
    obtain ⟨ll,rr⟩ := T.coords X.A v u
    change T.C.left j = _ at ll
    change T.C.right j = _ at rr
    refine ⟨T.site X.A v u,List.mem_map.mpr ⟨u,by simp,rfl⟩,?_⟩
    by_cases eq : i = (T.site X.A v u).i
    · exact .inl eq
    exact .inr (by simpa [ll,rr,eq] using hj)

theorem Step.unchanged_path (step : X.Step T Y r) (path : X.CleanPath (v,i) out ori)
    (pos : X.Positive) (away : T.away (v,i)) :
    Y.CleanPath (v,i) out ori := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨g,hg,hp⟩ := path.mark
    by_cases kept : ∀ j, T.visit j ≠ some g
    · refine ⟨g,?_,hp⟩
      rw [step.layout]
      exact (T.mem_next step.pos).mpr (.inr (T.mem_untouched.mpr ⟨hg,kept⟩))
    obtain ⟨j,hj⟩ := not_forall.mp kept
    refine ⟨_,step.fresh_group,T.mem_fresh.mpr ⟨j,?_⟩⟩
    rw [T.group_center (not_not.mp hj)]
    exact Finset.mem_filter.mpr ⟨hp,away⟩
  · intro U hu
    rw [path.top U hu,output,output,step.sites]
    have eq := T.project_outside X.A (fun w => X.B.f w U) (v,i) away
    change T.proj X.A v (X.B.f v U) i = X.B.f v U i at eq
    simp only [Layout.Round.mapped,Function.comp_apply,eq]
  intro l
  obtain ⟨V,clean⟩ := path.views l
  have off : V.Outside (T.sites X.A v) := by
    intro t ht
    obtain ⟨j,hl,hr,_⟩ := T.mem_sites X.A ht
    exact ⟨V.outside_site t ht step (.inl rfl) (fun e => (away j).1 (by rw [hl,e])),
      V.outside_site t ht step (.inr rfl) (fun e => (away j).2 (by rw [hr,e]))⟩
  obtain ⟨F,a,ex,fib,nn,low,frozen⟩ := V.freeze step path pos clean off
  refine ⟨⟨_,F,V.tests,V.ref,a,V.left,V.right,V.exterior,V.ne,V.pair,V.nested,V.off,
    ?_,V.projected_read clean off,V.projected_child off,nn,low,fun ne => frozen (.inl ne),
    ex,fib⟩,clean⟩
  intro U hu j ne
  rw [step.sites]
  exact V.projected_linear clean off (T.sites_pairwise X.A v) U hu j ne

end TriangleFree.Search.Position
