-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalMany
public import TriangleFree.LocalShuffle
public import TriangleFree.LiveTraceInsert

@[expose] public section

/-!
Insert all visits in a paid contraction. A root that survives a
center absorption retains its previous cumulative fee. Consequently
its current local fee may exceed the active price of the center.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
    {v : Fin n} {S : Finset (Word m)} {F : Word m → ℝ} {a : Prices ℝ m}
    {f : Word m → Word m} {t : GateTrack m}

theorem LocalShape.across (prev : LocalShape S F f t a) (L : List (ParitySite m))
    (pair : L.Pairwise ParitySite.Apart) (free : ∀ s ∈ L, Free f s)
    (pos : ∀ j, t.atSlot j → ∀ s ∈ L, (j = s.i ∨ j = s.j) → 0 < a j) :
    ∃ b, LocalShape S F (ParitySites.project L ∘ f) (t.across f L) b ∧
      ∀ i, (t.across f L).atSlot i →
        (t.atSlot i ∧ b i = a i) ∨ ∃ s ∈ L, i = s.i ∧ b i = 0 := by
  induction L generalizing f t a with
  | nil => exact ⟨a,prev,fun i h => .inl ⟨h,rfl⟩⟩
  | cons s L ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp pair
    let b : Prices ℝ m := fun i => if i = s.i then 0 else a i
    have next : LocalShape S F (s.project ∘ f) (t.push s (key f s)) b :=
      .push prev (free s List.mem_cons_self)
        (fun i hi => pos i hi _ List.mem_cons_self) (by simp [b])
        (fun i _ h => ite_eq_right h.1)
    have fresh (i) (hi : (t.push s (key f s)).atSlot i) (q) (hq : q ∈ L)
        (hit : i = q.i ∨ i = q.j) : 0 < b i := by
      have ne : i ≠ s.i := by
        intro e
        exact not_or.mpr (show s.i ≠ q.i ∧ s.i ≠ q.j from
          ⟨(front q hq).1,(front q hq).2.1⟩) (e ▸ hit)
      rw [show b i = a i from ite_eq_right ne]
      exact pos i (((slot_push.mp hi).resolve_left ne).1) _ (List.mem_cons_of_mem _ hq) hit
    obtain ⟨c,shape,spec⟩ := ih next tail
      (fun q hq => (free_apart (apart_symm (front q hq))).mpr
        (free _ (List.mem_cons_of_mem _ hq))) fresh
    refine ⟨c,shape,fun i hi => ?_⟩
    rcases spec i hi with ⟨old,eq⟩ | ⟨q,hq,eq,zero⟩
    · rcases slot_push.mp old with rfl | ⟨h,clear⟩
      · exact .inr ⟨_,List.mem_cons_self,rfl,eq.trans (ite_eq_left rfl)⟩
      exact .inl ⟨h,eq.trans (ite_eq_right clear.1)⟩
    exact .inr ⟨_,List.mem_cons_of_mem _ hq,eq,zero⟩

def Locally (X : Position W D K) (v : Fin n) (t : GateTrack m) :=
  ∃ a : Prices ℝ m, LocalShape (D v) (X.paid v) (X.B.f v) t a ∧
    ∀ i, t.atSlot i → X.p (v,i) ≤ a i

theorem Locally.refresh (loc : X.Locally v t) {q A c} (act : Active X.L X.S X.G q A c) :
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
    obtain ⟨A,_,x,_⟩ := step.child_lift hs (.inl rfl) true
    obtain ⟨B,_,y,_⟩ := step.child_lift hs (.inr rfl) true
    exact ⟨⟨A,x⟩,⟨B,y⟩⟩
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

end TriangleFree.Search.Position
