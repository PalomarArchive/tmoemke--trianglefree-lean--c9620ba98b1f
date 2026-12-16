-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveHistory

@[expose] public section

/-!
Within a phase, a row outside the reserve must have a protected
assignment whenever it is active. The reserve may include hidden
rows. Thus its definition can survive changes of the active layout.
At a simultaneous expiry every vanishing active row lies in it.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V P : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {R : Family n m}

def Reserve (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (R : Family n m) : Prop :=
  ∀ g ∈ X.L.groups, g.image X.B.frame.lab ∈ R ∨ ∃ U, X.Protected a bad g U

theorem reserve_initial (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) : X.Reserve a bad X.H :=
  fun g hg => .inl (X.B.frame.old g hg)

theorem Guided.reserve (walk : X.Guided a Y k) (start : X.Reserve a bad R)
    (h : Y.bits a ≠ Y.bits (Y.L.mate a)) : Y.Reserve a h R := by
  intro g hg
  rw [walk.trace.layout] at hg
  rcases start g hg with mem | ⟨U,alt⟩
  · have eq : Y.B.frame.lab = X.B.frame.lab := by
      obtain ⟨_,_,rfl⟩ := walk.trace.as_refresh
      rfl
    exact .inl (by rw [eq]; exact mem)
  exact .inr ⟨_,(walk.guard alt h).1⟩

theorem Guided.reserve_zero (walk : X.Guided a Y k) (start : X.Reserve a bad R)
    (hk : k ≠ 0) : ∀ g ∈ Y.L.groups, ∀ p ∈ g, Y.p p = 0 → g.image Y.B.frame.lab ∈ R := by
  intro g hg p hp zero
  rw [walk.trace.layout] at hg
  rcases start g hg with mem | ⟨U,alt⟩
  · have eq : Y.B.frame.lab = X.B.frame.lab := by
      obtain ⟨_,_,rfl⟩ := walk.trace.as_refresh
      rfl
    rw [eq]
    exact mem
  exact ((walk.safe alt hk p hp).ne' zero).elim

theorem PhasePath.reserve (path : X.PhasePath a bad Y b hy i k) (start : X.Reserve a bad R) :
    Y.Reserve b hy R := by
  induction path with
  | start => exact start
  | @push Z V U z hz hv _ _ _ _ A c act T r prev tr guided _ _ pos _ _ step fixed ih =>
    have ready := step.ready pos (step.witnessed (tr.witnessed prev.eligible.witnesses))
    intro g hg
    rw [step.layout] at hg
    rcases (T.mem_next step.pos).mp hg with new | stay
    · subst g
      exact .inr ⟨_,step.protects_new ready⟩
    rcases guided.reserve ih hv g (T.mem_untouched.mp stay).1 with mem | ⟨B,alt⟩
    · have eq (p) (hp : p ∈ g) : U.B.frame.lab p = V.B.frame.lab p := by
        rw [step.labels]
        exact T.renew_away V.B.frame.lab (directions A c) (T.untouched_away stay hp)
      exact .inl (by rw [Finset.image_congr eq]; exact mem)
    exact .inr ⟨_,step.carry_protected alt stay ready fixed⟩

theorem Stopped.reserve (stop : P.Stopped X a bad V) (start : X.Reserve a bad R) :
    ∃ b, ∃ h : V.bits b ≠ V.bits (V.L.mate b), X.SameTargets a bad V b h ∧ V.Reserve b h R := by
  obtain ⟨_,Y,b,hy,_,_,_,_,path,walk,_⟩ := stop
  obtain ⟨h,_⟩ := walk.trace.same_targets b hy
  exact ⟨b,h,path.fixed.trans (walk.trace.fixed h),walk.reserve (path.reserve start) h⟩

theorem Stopped.reserve_zero (stop : P.Stopped X a bad V) (start : X.Reserve a bad R) :
    ∀ g ∈ V.L.groups, ∀ p ∈ g, V.p p = 0 → g.image V.B.frame.lab ∈ R := by
  obtain ⟨_,_,_,_,_,_,_,_,path,walk,last⟩ := stop
  apply walk.reserve_zero (path.reserve start)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := last
  omega

theorem Stopped.reserve_witness (stop : P.Stopped X a bad V) (start : X.Reserve a bad R) :
    ∃ g ∈ V.L.groups, ∃ p ∈ g, V.p p = 0 ∧ g.image V.B.frame.lab ∈ R := by
  obtain ⟨g,hg,p,hp,zero⟩ := stop.1.zero
  exact ⟨g,hg,p,hp,zero,stop.reserve_zero start g hg p hp zero⟩

end TriangleFree.Search.Position
