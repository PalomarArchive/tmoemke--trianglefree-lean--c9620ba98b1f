-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertStep

@[expose] public section

/-!
The local fee accounting and positivity of hidden children depend only
on the stored projections and the charges. In particular, the two
witnesses for a nonconstant child may be any input words.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

open Position Position.GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {T : X.L.Round k} {r : Port n m}
    {v : Fin n} {t : GateTrack m}

theorem Step.slot_inherits (step : X.Step T Y r) {i : Fin m}
    (clear : ∀ s ∈ T.sites X.A v, i ≠ s.i ∧ i ≠ s.j) : T.away (v,i) := by
  by_contra used
  obtain ⟨s,hs,h⟩ := step.site_of_used used
  exact (not_or.mpr (clear s hs)) h

noncomputable def slope (X : Cut W D K) (q : Port n m → ℝ) (v : Fin n) : Prices ℝ m :=
  fun i => q (v,i) - X.p (v,i)

def Locally (X : Cut W D K) (v : Fin n) (t : GateTrack m) :=
  ∃ a : Prices ℝ m, LocalShape (D v) (X.paid v) (X.B.f v) t a ∧
    ∀ i, t.atSlot i → X.p (v,i) ≤ a i

theorem Locally.refresh (loc : X.Locally v t) {q A c} (act : Light X.L X.S X.G q A c) :
    (X.refresh act).Locally v t := by
  obtain ⟨a,prev,cost⟩ := loc
  refine ⟨a + X.slope q v,.move prev (X.slope q v) ?_ (fun _ _ => rfl),?_⟩
  · intro U
    rw [paid,paid,(X.refresh act).payment.full,X.payment.full]
    rw [show (X.refresh act).B.f = X.B.f from rfl, show (X.refresh act).p = q from rfl]
    change priced K X.H X.B.π X.B.fee v U + priceScore q v (X.B.f v U) = _
    simp only [pay,slope,priceScore,sub_mul,Finset.sum_sub_distrib,
      asScalar,indicator]
    rw [add_assoc,add_sub_cancel]
  intro i hi
  change q (v,i) ≤ a i + (q (v,i) - X.p (v,i))
  linarith [cost i hi]

theorem Step.local_push (step : X.Step T Y r) (prev : X.Locally v t)
    (mark : ∀ i, t.atSlot i → X.L.marked (v,i)) (pos : X.Positive) :
    Y.Locally v (t.across (X.B.f v) (T.sites X.A v)) := by
  obtain ⟨a,h,price⟩ := prev
  have free (s) (hs : s ∈ T.sites X.A v) : Free (X.B.f v) s := by
    obtain ⟨A,B,e⟩ := step.test v s hs
    constructor
    · by_cases hi : X.B.f v A s.i = true
      · exact ⟨A,hi⟩
      exact ⟨B,by simp [e,flip,hi]⟩
    by_cases hj : X.B.f v A s.j = true
    · exact ⟨A,hj⟩
    exact ⟨B,by simp [e,flip,hj]⟩
  have old (i) (hi : t.atSlot i) : 0 < a i := (pos _ (mark _ hi)).trans_le (price _ hi)
  obtain ⟨b,shape,spec⟩ := h.across _ (T.sites_pairwise X.A v) free
    (fun i hi _ _ _ => old i hi)
  refine ⟨b,by rw [step.same_score,step.sites]; exact shape,fun i hi => ?_⟩
  rcases spec _ hi with ⟨ok,eq⟩ | ⟨s,hs,rfl,zero⟩
  · rw [eq]
    by_cases fr : (v,i) ∈ T.fresh
    · rw [step.prices.fresh _ fr]
      exact (old i ok).le
    by_cases away : T.away (v,i)
    · rw [step.prices.keep _ away fr]
      exact price i ok
    rw [step.prices.hidden _ away]
    exact (old i ok).le
  obtain ⟨_,left,_⟩ := T.mem_sites X.A hs
  rw [zero,step.prices.fresh _ (T.fresh_of_left left)]

end TriangleFree.Search.Cut
