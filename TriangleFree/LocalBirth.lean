-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathClean

@[expose] public section

/-!
Expose one visit at its insertion. All other visits are disjoint,
so projecting them keeps the two children on the exterior. The
new output is their reference parity and carries zero initial fee.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m h k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
    {v : Fin n} {s : ParitySite m} {i : Fin m}
    {out : Word m → Fin (h+1) → ZMod 2} {ori : Word m → Bool}

theorem split_site {L : List (ParitySite m)} (pair : L.Pairwise ParitySite.Apart)
    (hs : s ∈ L) :
    ∃ R : List (ParitySite m),
      (∀ U, ParitySites.project L U = s.project (ParitySites.project R U)) ∧
      (∀ U, ParitySites.project R U s.i = U s.i ∧ ParitySites.project R U s.j = U s.j) := by
  induction L with
  | nil => simp at hs
  | cons t L ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp hs with eq | hs
    · subst t
      have left (U) : ParitySites.project L U s.i = U s.i :=
        ParitySites.outside (fun q hq => ⟨(front q hq).1,(front q hq).2.1⟩) U
      have right (U) : ParitySites.project L U s.j = U s.j :=
        ParitySites.outside (fun q hq => (front q hq).2.2) U
      refine ⟨L,?_,fun U => ⟨left U,right U⟩⟩
      clear hs ih left right pair tail
      induction L with
      | nil => exact fun _ => rfl
      | cons q R rec =>
        intro U
        have rest := rec
          (fun w hw => front w (List.mem_cons_of_mem q hw))
        simp only [ParitySites.project,Function.comp_apply]
        rw [← s.commute q (by
          obtain ⟨a,b,c,d⟩ := front q (by simp)
          exact ⟨a,b,c,d⟩)]
        exact rest _
    obtain ⟨R,eq,same⟩ := ih tail hs
    obtain ⟨a,b,c,d⟩ := front s hs
    exact ⟨t::R,fun U => eq (t.project U),fun U =>
      ⟨(same _).1.trans (t.outside _ a.symm c.symm),
       (same _).2.trans (t.outside _ b.symm d.symm)⟩⟩

theorem Step.frozen_input (step : X.Step T Y r) (v : Fin n) :
    FiberMax (D v) (priced K Y.H Y.B.π Y.B.fee v) (X.B.f v) (shift X.G (X.p - Y.p) v) := by
  constructor
  · intro U hu
    rw [step.raw]
    exact add_le_add_left ((X.B.fiber v).bound _ hu) _
  intro V hv
  obtain ⟨U,hu,rfl,e⟩ := (X.B.fiber v).attained V hv
  exact ⟨U,hu,rfl,by rw [step.raw,e]; rfl⟩

private theorem bit_pair (a b c : Bool) :
    (if a then (1:ZMod 2) else 0) + ((if b then 1 else 0) + (if c then 1 else 0)) =
    if xor a (xor b c) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> decide

theorem Step.top_view (step : X.Step T Y r) (hs : s ∈ T.sites X.A v)
    (child : i = s.i ∨ i = s.j)
    (top : ∀ U ∈ D v, out U (Fin.last h) = Y.output (v,s.i) U)
    (orient : ∀ U ∈ D v, branchBit out ori (Fin.last h) U = X.B.f v U i) :
    ∃ V : Y.PathView (v,s.i) out ori (Fin.last h), V.Clean := by
  obtain ⟨R,eq,same⟩ := split_site (T.sites_pairwise X.A v) hs
  obtain ⟨j,ne,set⟩ : ∃ j : Fin m, i ≠ j ∧ ({s.i,s.j} : Finset (Fin m)) = {i,j} := by
    rcases child with rfl | rfl
    · exact ⟨_,s.distinct,rfl⟩
    exact ⟨_,s.distinct.symm,by rw [Finset.pair_comm]⟩
  let view := ParitySites.project R ∘ X.B.f v
  let base := ParitySites.score R ((D v).image (X.B.f v)) (shift X.G (X.p - Y.p) v)
  have read (U) : Y.B.f v U = s.project (view U) := by
    rw [step.sites]
    exact eq _
  have ext : Exchange ((D v).image view) base := by
    rw [show view = _ from rfl,← Finset.image_image]
    exact ParitySites.exchange R (by
      rw [← X.B.dom]
      exact shift_exchange X.B.exchange _ v)
  have fiber : FiberMax (D v) (priced K Y.H Y.B.π Y.B.fee v) view base :=
    (step.frozen_input v).comp (ParitySites.fiber _ _ _)
  let pair : Finset (Fin m) := {s.i,s.j}
  let exterior := pairᶜ
  have off : i ∉ exterior ∧ j ∉ exterior := by unfold exterior pair; rw [set]; simp
  have outside : s.i ∉ exterior := by simp [exterior,pair]
  refine ⟨⟨view,base,fun _ => pair,fun _ => s.reference,0,i,j,exterior,ne,set,
    fun _ => by simp [pair,set],off,?_,?_,?_,fun _ => le_rfl,fun _ _ => rfl,
    fun no => (no rfl).elim,ext,?_⟩,fun _ => disjoint_compl_left,outside⟩
  · intro U hu a ha
    change Y.B.f v U a = _
    change a ≠ s.i at ha
    rw [read]
    by_cases hj : a = s.j
    · subst a
      simp [s.erased,exterior,pair]
    simp [s.outside _ ha hj,exterior,pair,ha,hj]
  · intro U hu a ha
    rw [le_antisymm (Fin.le_last a) ha,top U hu]
    change _ = if Y.B.f v U s.i then (1 : ZMod 2) else 0
    rw [read,s.mark]
    simp only [siteBit,parity,pair,Finset.sum_pair s.distinct]
    exact bit_pair _ _ _
  · intro U hu
    rw [orient U hu]
    rcases child with rfl | rfl
    · exact (same _).1.symm
    exact (same _).2.symm
  rw [show withFees base (fun _ : Fin (h+1) => pair) (fun _ => s.reference) 0 = base by
    funext U; simp [withFees]]
  exact fiber

end TriangleFree.Search.Position
