-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalProjection

@[expose] public section

/-!
Reference words at a cut of a recorded forest. A child being followed
moves to the first coordinate of each consuming visit. The original
maximizer supplied by the forest makes every such output zero. This
works separately for both orientations of each site in the initial
block and for an arbitrary list of later ancestors.
-/
namespace TriangleFree.Search.Position.GateTrack

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ}
    {B J L : List (ParitySite m)} {s : ParitySite m}
    {f : Word m → Word m} {t : GateTrack m} {i : Fin m}
    {p : GateKey m} {z : Word m → Prop}

def Unlit : List (ParitySite m) → Fin m → Word m → Prop
  | [], _, _ => True
  | s::J, i, X => ((i = s.i ∨ i = s.j) → s.project X s.i = false) ∧
      Unlit J (up s i) (s.project X)

theorem Refs.trail (refs : (t.across f J).Refs S F) (old : t i p z) (b : Bool) :
    ∃ U, MaxWord S F U ∧ z U ∧ p.1 U = b ∧ Unlit J i (f U) := by
  induction J generalizing f t i z with
  | nil =>
    obtain ⟨U,top,h,e⟩ := refs _ _ _ old b
    exact ⟨U,top,h,e,True.intro⟩
  | cons s J ih =>
    have next : t.push s (key f s) (up s i) p (extend s (key f s) i z) :=
      .inr ⟨_,_,old,rfl,rfl⟩
    obtain ⟨U,top,h,e,rest⟩ := ih (f := s.project ∘ f) refs next
    by_cases hit : i = s.i ∨ i = s.j
    · rw [extend,ite_eq_left hit] at h
      exact ⟨U,top,h.1,e,fun _ => h.2,rest⟩
    rw [extend,ite_eq_right hit] at h
    exact ⟨U,top,h,e,fun yes => (hit yes).elim,rest⟩

theorem Refs.site (refs : (t.across f (B ++ J)).Refs S F) (pair : B.Pairwise ParitySite.Apart)
    (hs : s ∈ B) (b : Bool) :
    ∃ U, MaxWord S F U ∧ f U s.i = b ∧ s.project (f U) s.i = false ∧
      Unlit (B ++ J) s.i (f U) := by
  induction B generalizing t f with
  | nil => simp at hs
  | cons r B ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp pair
    rw [List.cons_append,across] at refs
    rcases List.mem_cons.mp hs with eq | hs
    · subst r
      have new : t.push s (key f s) s.i (key f s) (fun U => (key f s).2 U = false) :=
        .inl ⟨rfl,rfl,rfl⟩
      obtain ⟨U,top,off,eq,rest⟩ := refs.trail new b
      refine ⟨U,top,eq,off,fun _ => off,?_⟩
      rw [up,ite_eq_left (Or.inl rfl)]
      exact rest
    obtain ⟨U,top,eq,off,rest⟩ := ih refs tail hs
    obtain ⟨a,c,d,e⟩ := front s hs
    have away : ¬(s.i = r.i ∨ s.i = r.j) := not_or.mpr ⟨a.symm,d.symm⟩
    simp only [Function.comp_apply,s.mark,r.outside _ a.symm d.symm,
      r.outside _ c.symm e.symm] at eq off
    refine ⟨U,top,eq,by rw [s.mark]; exact off,fun yes => (away yes).elim,?_⟩
    rw [up,ite_eq_right away]
    exact rest

theorem forest_site (refs : (GateTrack.empty m |>.across id (L ++ B ++ J)).Refs S F)
    (pair : B.Pairwise ParitySite.Apart) (hs : s ∈ B) (b : Bool) :
    ∃ U, MaxWord S F U ∧ ParitySites.project L U s.i = b ∧
      s.project (ParitySites.project L U) s.i = false ∧
      Unlit (B ++ J) s.i (ParitySites.project L U) := by
  rw [List.append_assoc,(append_blocks L (B ++ J) id (empty m)).2] at refs
  exact refs.site pair hs b

end TriangleFree.Search.Position.GateTrack
