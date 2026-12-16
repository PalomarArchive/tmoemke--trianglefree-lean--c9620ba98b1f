-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveCarry
public import TriangleFree.LivePhasePath

@[expose] public section

/-!
A protected center gains exactly the descent of the bound through a
guided search. A center still active after several contractions has
either this protection or the same marks and labels as at phase start.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {U : Assignment n m} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {g : Finset (Port n m)}

namespace Guided
variable (walk : X.Guided a Y k) (old : X.Protected a bad g U)
include walk old

theorem fee_gain (h : Y.bits a ≠ Y.bits (Y.L.mate a)) :
    Y.Protected a h g U ∧ ∀ p ∈ g, Y.p p = X.p p + (X.value - Y.value) := by
  induction walk with
  | start => exact ⟨old,fun p _ => by simp⟩
  | @extend V i hv t _ _ Q seg ih =>
    obtain ⟨mid,eq⟩ := ih hv
    obtain ⟨last,speed⟩ := mid.motion Q Q.down seg t seg.positive.le le_rfl
    refine ⟨last,fun p hp => ?_⟩
    rw [seg.descent _ seg.positive.le le_rfl]
    change V.along (Q.speed Q.down) t p = _
    rw [(speed p hp).2,eq p hp]
    abel

theorem guard (h : Y.bits a ≠ Y.bits (Y.L.mate a)) :
    Y.Protected a h g U ∧ (k ≠ 0 → ∀ p ∈ g, X.p p < Y.p p) := by
  obtain ⟨new,eq⟩ := walk.fee_gain old h
  refine ⟨new,fun hk p hp => ?_⟩
  rw [eq p hp]
  exact lt_add_of_pos_right _ (sub_pos.mpr (walk.trace.descent.2 hk))

theorem safe (hk : k ≠ 0) : ∀ p ∈ g, 0 < Y.p p := by
  obtain ⟨h,_⟩ := walk.trace.same_targets a bad
  exact fun p hp => (X.now.funds.nonneg p ⟨g,old.live,hp⟩).trans_lt
    ((walk.guard old h).2 hk p hp)

end Guided

namespace PhasePath
variable (path : X.PhasePath a bad Y b hy i k)
include path

theorem provenance (g : Finset (Port n m)) (hg : g ∈ Y.L.groups) :
    (g ∈ X.L.groups ∧ ∀ p ∈ g, Y.B.frame.lab p = X.B.frame.lab p) ∨
      ∃ U, Y.Protected b hy g U := by
  induction path with
  | start => exact .inl ⟨hg,fun _ _ => rfl⟩
  | @push Z V R z hz hv _ _ _ _ A c act T r prev tr guided _ _ pos _ _ step fixed ih =>
    have ready := step.ready pos (step.witnessed (tr.witnessed prev.eligible.witnesses))
    rw [step.layout] at hg
    rcases (T.mem_next step.pos).mp hg with new | stay
    · subst g
      exact .inr ⟨_,step.protects_new ready⟩
    have old : g ∈ Z.L.groups := by
      rw [← tr.layout]
      exact (T.mem_untouched.mp stay).1
    rcases ih old with ⟨orig,eq⟩ | ⟨U,alt⟩
    · refine .inl ⟨orig,fun p hp => ?_⟩
      rw [step.labels]
      refine (T.renew_away V.B.frame.lab (directions A c) (T.untouched_away stay hp)).trans ?_
      have same : V.B.frame.lab = Z.B.frame.lab := by
        obtain ⟨_,_,rfl⟩ := tr.as_refresh
        rfl
      exact (congrFun same p).trans (eq p hp)
    exact .inr ⟨_,step.carry_protected (guided.guard alt hv).1 stay ready fixed⟩

theorem guarded (g : Finset (Port n m)) (hg : g ∈ Y.L.groups) :
    g ∈ X.L.groups ∨ ∃ U, Y.Protected b hy g U :=
  (path.provenance g hg).imp_left And.left

end PhasePath
end TriangleFree.Search.Position
