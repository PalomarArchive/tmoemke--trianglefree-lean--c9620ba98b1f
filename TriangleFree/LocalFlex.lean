-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalPick
public import TriangleFree.LocalStrip
public import TriangleFree.DecodeKeys

@[expose] public section

/-!
References give flexibility at every level of an arbitrary local
projection history. The induction peels off the desired root, and
moves its positive fee into an exterior bonus. On the chosen branch
the reference is zero at that root, so the bonus retains the
nonnegative gain condition needed at the next level.
-/
namespace TriangleFree.Search.Position
open GateTrack
open scoped Classical

variable {m : ℕ} {S : Finset (Word m)} {F K h : Word m → ℝ}
    {f : Word m → Word m} {t : GateTrack m} {a : Prices ℝ m}
    {A : Word m} {s : ParitySite m} {i : Fin m}
    {p : GateKey m} {z : Word m → Prop}


theorem LocalShape.smaller (shape : LocalShape S F f t a) (s : ParitySite m) :
    t.keys.card < (t.push s (key f s)).keys.card := by
  apply Finset.card_lt_card
  refine ⟨fun q hq => mem_keys.mpr (push_has.mpr (.inr (mem_keys.mp hq))),fun rev => ?_⟩
  exact shape.fresh s (mem_keys.mp (rev (mem_keys.mpr (push_has.mpr (.inl rfl)))))

namespace LocalShape

theorem branch (shape : LocalShape S F f t a)
    (score : ∀ U, K U = F U + h (f U))
    (refs : ∀ q w, t i q w → ∀ c : Bool, ∃ U, MaxWord S K U ∧ w U ∧ q.1 U = c ∧
      Gain h (f U))
    (pos : 0 < a i) (path : t i p z)
    (top : MaxWord S K A) (off : f A i = false) (r : Bool) :
    ∃ B, MaxWord S K B ∧ f B = f A ∧ z B ∧ p.1 B = r := by
  generalize size : t.keys.card = n
  induction n using Nat.strong_induction_on generalizing t F h f a A i p z with
  | ind n ih =>
    obtain ⟨g,u,b,s,rfl,rfl,rfl,below,_,_,child⟩ := shape.strip i ⟨p,z,path⟩
    let G := fun U => F U - a s.i * asScalar (s.project (g U) s.i)
    let d := fun V => h (s.project V) + a s.i * asScalar (s.project V s.i)
    have eq (U) : K U = G U + d (g U) := by
      rw [score,Function.comp_apply]
      dsimp only [G,d]
      ring
    have choose (j) (hj : j = s.i ∨ j = s.j) (c : Bool) :
        ∃ V, MaxWord S K V ∧ s.project (g V) = s.project (g A) ∧ g V j = c :=
      below.pick (h := h) (s := s) pos eq
        (refs (key g s) (fun U => s.project (g U) s.i = false) (.inl ⟨rfl,rfl,rfl⟩))
        top off j hj c
    rcases path with ⟨_,rfl,rfl⟩ | ⟨j,w,ok,e,rfl⟩
    · obtain ⟨V,hV,same,bit⟩ := choose s.i (.inl rfl) r
      exact ⟨V,hV,same,(congrFun same s.i).trans off,bit⟩
    have hit : j = s.i ∨ j = s.j := by
      by_contra no
      rw [up,ite_eq_right no] at e
      exact no (.inl e.symm)
    obtain ⟨V,hV,same,bit⟩ := choose j hit false
    have lower (q w) (hq : u j q w) (c : Bool) :
        ∃ U, MaxWord S K U ∧ w U ∧ q.1 U = c ∧ Gain d (g U) := by
      have old : (u.push s (key g s)) s.i q
          (fun U => w U ∧ s.project (g U) s.i = false) :=
        .inr ⟨j,w,hq,e,(ite_eq_left hit).symm⟩
      obtain ⟨U,hU,⟨hw,hz⟩,hc,hg⟩ := refs _ _ old c
      exact ⟨U,hU,hw,hc,Gain.project hg pos hz⟩
    obtain ⟨B,hB,fixed,hz,hb⟩ := ih u.keys.card ((below.smaller s).trans_eq size) below eq lower (child j ⟨p,w,ok⟩ hit) ok hV bit rfl
    have keep : s.project (g B) = s.project (g A) := (congrArg s.project fixed).trans same
    rw [extend,ite_eq_left hit]
    exact ⟨B,hB,keep,⟨hz,(congrFun keep s.i).trans off⟩,hb⟩


end LocalShape

theorem LocalShape.flex (shape : LocalShape S F f t a)
    (refs : t.Refs S F) (live : t.Live a) : t.Flex S F f := by
  intro i p z path A top off b
  refine shape.branch (h := fun _ => 0) (fun U => (add_zero _).symm) ?_
    (live i ⟨_,_,path⟩) path top off b
  intro q w hq c
  obtain ⟨U,hU,hz,hc⟩ := refs i q w hq c
  exact ⟨U,hU,hz,hc,fun _ _ _ _ => le_rfl⟩

end TriangleFree.Search.Position
