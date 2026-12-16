-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalMany
public import TriangleFree.LocalShuffle

@[expose] public section

/-!
The unrestricted projection map remembers which sites have already
been used. Every surviving bit can be toggled in isolation. For each
used site its first input varies on some fiber of the map, so this
input cannot be read from any surviving coordinate.
-/
namespace TriangleFree.Search.Position.LocalShape

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ}
    {f : Word m → Word m} {t : GateTrack m} {a : Prices ℝ m} {p : GateKey m}

private theorem project_toggle (s : ParitySite m) {i : Fin m}
    (hi : i ≠ s.j) (U : Word m) :
    s.project (flip U i i) = flip (s.project U) i i := by
  funext k
  by_cases e : k = s.i
  · subst k
    by_cases h : s.i = i
    · subst i
      simp only [s.mark, flip, s.distinct.symm, or_self,
        ↓reduceIte]
      cases s.reference <;> cases U s.i <;> cases U s.j <;> rfl
    simp [s.mark,flip,h,hi.symm]
  by_cases d : k = s.j
  · subst k
    simp [s.erased,flip,hi.symm]
  simp [s.outside _ e d, flip]

theorem toggle (shape : LocalShape S F f t a) (i : Fin m) (live : ∃ U, f U i = true)
    (V : Word m) : ∃ W, f W = flip (f V) i i := by
  induction shape with
  | start identity _ _ =>
    rw [identity]
    exact ⟨_,rfl⟩
  | move _ _ _ _ ih => exact ih live
  | @push F f t a s b prev free _ _ _ ih =>
    obtain ⟨U,h⟩ := live
    have ne : i ≠ s.j := by
      intro e
      simp [e,s.erased] at h
    have active : ∃ W, f W i = true := by
      by_cases e : i = s.i
      · exact e.symm ▸ free.1
      exact ⟨U, by simpa [s.outside _ e ne] using h⟩
    obtain ⟨W,hw⟩ := ih active
    exact ⟨W, (congrArg s.project hw).trans (project_toggle s ne _)⟩

private theorem project_double (s : ParitySite m) (U : Word m) :
    s.project (flip (flip U s.i s.i) s.j s.j) = s.project U := by
  funext k
  by_cases e : k = s.i
  · subst k
    simp only [s.mark,flip,s.distinct,s.distinct.symm,or_self,↓reduceIte]
    cases s.reference <;> cases U s.i <;> cases U s.j <;> rfl
  by_cases d : k = s.j
  · subst k
    rw [s.erased,s.erased]
  simp [s.outside _ e d,flip,e,d]

theorem hidden (shape : LocalShape S F f t a) (hp : t.Has p) :
    ∃ U V, f U = f V ∧ p.1 U ≠ p.1 V := by
  induction shape with
  | start _ _ _ =>
    obtain ⟨_,_,h⟩ := hp
    exact False.elim h
  | move _ _ _ _ ih => exact ih hp
  | @push F f t a s b prev free _ _ _ ih =>
    obtain ⟨_,_,h⟩ := hp
    rcases h with ⟨_,rfl,_⟩ | ⟨j,w,ok,_⟩
    · let U : Word m := fun _ => false
      obtain ⟨V,hv⟩ := prev.toggle s.i free.1 U
      obtain ⟨W,hw⟩ := prev.toggle s.j free.2 V
      rw [hv] at hw
      refine ⟨W,U,(congrArg s.project hw).trans (project_double s _),?_⟩
      change f W s.i ≠ f U s.i
      simp [hw,flip,s.distinct]
    obtain ⟨U,V,eq,diff⟩ := ih ⟨j,w,ok⟩
    exact ⟨U,V,congrArg s.project eq,diff⟩

theorem fresh (shape : LocalShape S F f t a) (s : ParitySite m) :
    ¬t.Has (GateTrack.key f s) := by
  intro hp
  obtain ⟨U,V,eq,diff⟩ := shape.hidden hp
  exact diff (congrFun eq s.i)

theorem exchange (shape : LocalShape S F f t a) :
    ∃ G, FiberMax S F f G ∧ Exchange (S.image f) G := by
  induction shape with
  | start _ fiber ex => exact ⟨_,fiber,ex⟩
  | @move F f t a H b _ q score _ ih =>
    obtain ⟨G,fiber,ex⟩ := ih
    refine ⟨adjust G q,?_,exchange_adjust ex q⟩
    constructor
    · intro U hu
      rw [score,adjust]
      exact add_le_add_left (fiber.bound U hu) _
    intro V hv
    obtain ⟨U,hu,rfl,eq⟩ := fiber.attained V hv
    exact ⟨U,hu,rfl,by rw [score,adjust,eq]⟩
  | @push F f t a s b _ _ _ _ _ ih =>
    obtain ⟨G,fiber,ex⟩ := ih
    refine ⟨_,fiber.comp (s.fiber _ _),?_⟩
    rw [← Finset.image_image]
    exact s.exchange ex

variable {i : Fin m} {z : Word m → Prop}

private theorem both (shape : LocalShape S F f t a) (h : t i p z) (U) (hz : z U) :
    f U i = false ∧ p.2 U = false := by
  induction shape generalizing i z with
  | start _ _ _ => exact False.elim h
  | move _ _ _ _ ih => exact ih h hz
  | @push F f t a s b _ _ _ _ _ ih =>
    rcases h with ⟨rfl,rfl,rfl⟩|⟨j,w,prev,rfl,rfl⟩
    · exact ⟨hz,hz⟩
    by_cases hit : j = s.i ∨ j = s.j
    · rw [GateTrack.extend,ite_eq_left hit] at hz
      rw [GateTrack.up,ite_eq_left hit]
      exact ⟨hz.2,(ih prev hz.1).2⟩
    rw [GateTrack.extend,ite_eq_right hit] at hz
    obtain ⟨ne,ne'⟩ := not_or.mp hit
    rw [GateTrack.up,ite_eq_right hit,Function.comp_apply,s.outside _ ne ne']
    exact ih prev hz

theorem zero (shape : LocalShape S F f t a) (h : t i p z) (U) (hz : z U) :
    f U i = false := (shape.both h U hz).1

theorem beneath (shape : LocalShape S F f t a) (h : t i p z) (U) (hz : z U) :
    p.2 U = false := (shape.both h U hz).2

end TriangleFree.Search.Position.LocalShape
