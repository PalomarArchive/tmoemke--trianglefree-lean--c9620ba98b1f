-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchRelease

@[expose] public section

/-!
Insert a positive cut strictly inside the first actual price segment
after a new contraction. No event is required at this cut. The
remaining half still ends at the original event, and all path
references can be restarted at the cut.
-/
namespace TriangleFree.Search.Position.LiveSegment
open TriangleFree.Dual
noncomputable section

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Z : Position W D K} {d : Port n m → ℝ} {l : ℝ} (seg : Z.LiveSegment d l)
    {t : Fin n → GateTrack m} {T : X.L.Round k} {r : Port n m}

include seg

theorem midAct : Active Z.L Z.S Z.G (Z.along d (l / 2)) Z.A Z.c :=
  seg.keep _ (half_pos seg.positive).le (half_lt_self seg.positive).le

def middle := Z.refresh seg.midAct

theorem middle_positive : seg.middle.Positive :=
  seg.interior _ (half_pos seg.positive) (half_lt_self seg.positive)

theorem middle_along (s : ℝ) :
    seg.middle.along d s = Z.along d (l / 2 + s) := by
  funext p
  change Z.p p + l / 2 * d p + s * d p = Z.p p + (l / 2 + s) * d p
  ring

private theorem middle_turn {v : Fin n} {i j : Fin m}
    (turn : Turn (seg.middle.S v) (seg.middle.current v) (seg.middle.A v) i j) :
    Turn (Z.S v) (Z.current v) (Z.A v) i j :=
  ⟨turn.1,((seg.interval v _ _ (half_pos seg.positive) (half_lt_self seg.positive)).mp turn.2).1⟩

theorem tail : seg.middle.LiveSegment d (l/2) := by
  have terminal : seg.middle.along d (l/2) = Z.along d l := by
    rw [seg.middle_along,add_halves]
  refine ⟨⟨seg.direction.legal,?_,?_,?_,seg.direction.slope⟩,half_pos seg.positive,?_,?_⟩
  · intro p hp z
    exact ((seg.middle_positive p hp).ne' z).elim
  · intro v i j turn
    exact seg.direction.safe _ _ _ (seg.middle_turn turn)
  · intro p hp yes
    obtain ⟨j,turn,eq⟩ := seg.direction.neutral p hp yes
    exact ⟨j,seg.retains _ _ _ turn eq _ (half_pos seg.positive).le
      (half_lt_self seg.positive).le,eq⟩
  · intro s hs hsl
    rw [seg.middle_along]
    exact seg.keep _ (add_nonneg (half_pos seg.positive).le hs) (by linarith)
  rcases seg.event with ⟨p,hp,neg,z⟩ | ⟨v,i,j,turn,no,up⟩
  · exact .inl ⟨p,hp,neg,by rw [terminal,z]⟩
  exact .inr ⟨v,i,j,by rw [terminal]; exact turn,fun h => no (seg.middle_turn h),up⟩

omit seg in
private theorem same_refresh {p q : Port n m → ℝ}
    (act : Active Z.L Z.S Z.G p Z.A Z.c) (act' : Active Z.L Z.S Z.G q Z.A Z.c)
    (eq : p = q) : Z.refresh act = Z.refresh act' := by
  subst p
  rfl

theorem middle_endpoint : Z.refresh (seg.keep l seg.positive.le le_rfl) =
    seg.middle.refresh (seg.tail.keep (l/2) seg.tail.positive.le le_rfl) := by
  exact same_refresh (Z := Z) (q := seg.middle.along d (l/2))
    (seg.keep _ seg.positive.le le_rfl) (seg.tail.keep _ seg.tail.positive.le le_rfl)
    (by rw [seg.middle_along,add_halves])

theorem middle_peak (U : Assignment n m)
    (old : ∀ v, MaxWord (Z.S v) (Z.current v) (U v))
    (last : ∀ v, MaxWord (Z.S v)
      ((Z.refresh (seg.keep l seg.positive.le le_rfl)).current v) (U v)) :
    ∀ v, MaxWord (seg.middle.S v) (seg.middle.current v) (U v) := by
  intro v
  refine ⟨(old v).1,fun Y hy => ?_⟩
  have e := (last v).2 Y hy
  change shift Z.G (Z.along d l) v Y ≤ shift Z.G (Z.along d l) v (U v) at e
  change shift Z.G (Z.along d (l/2)) v Y ≤ shift Z.G (Z.along d (l/2)) v (U v)
  simp only [Z.along_current,motion] at e ⊢
  linarith [(old v).2 Y hy]

theorem middle_continues : Z.Continues seg.middle := by
  intro v i h out ori path start
  exact ⟨i,h,out,path.refresh seg.midAct,
    (seg.path_refs path.model start _ (half_pos seg.positive).le
      (half_lt_self seg.positive).le).start (seg.middle_positive _ path.mark),fun _ h => h⟩

theorem middle_track (track : Z.Tracked t) : seg.middle.Tracked t := by
  refine ⟨?_,fun v => (track.locally v).refresh seg.midAct,track.marked,track.off⟩
  intro v i p z tracked
  obtain ⟨h,out,path,start,hz⟩ := track.paths v i p z tracked
  exact ⟨h,out,path.refresh seg.midAct,
    (seg.path_refs path.model start _ (half_pos seg.positive).le
      (half_lt_self seg.positive).le).start (seg.middle_positive _ path.mark),hz⟩

theorem middle_funded (step : X.Step T Z r) (funds : X.FundedRows) :
    seg.middle.FundedRows := by
  intro a ha
  by_cases live : ∃ g ∈ Z.L.groups, g.image Z.B.frame.lab = a
  · obtain ⟨g,hg,rfl⟩ := live
    obtain ⟨p,hp⟩ := Z.L.present _ hg
    exact (seg.middle_positive p ⟨_,hg,hp⟩).trans_eq (seg.middle.payment.live g hg p hp).symm
  have off : ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ≠ a := fun g hg e => live ⟨_,hg,e⟩
  change a ∈ Z.H at ha
  have old : a ∈ X.H := by
    rw [step.row] at ha
    refine (Finset.mem_insert.mp ha).resolve_left fun e => ?_
    apply off _ step.fresh_group
    rw [step.labels,e]
    rfl
  exact (funds _ old).trans_eq ((step.fees _ old).symm.trans
    ((Z.payment.fixed _ ha off).trans (seg.middle.payment.fixed _ ha off).symm))

end
end TriangleFree.Search.Position.LiveSegment
