-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertLocal
public import TriangleFree.CertDecodeKeys

@[expose] public section

/-!
Projection history for signed certificates. The original turn polarity
is recorded even at cuts whose references no longer maximize the table.
The static forest therefore suffices to restart the price invariant.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

open Position Position.GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y : Cut W D K} {L R : Fin n → List (ParitySite m)}

inductive ProjectionHistory (P : Cut W D K) :
    Cut W D K → (Fin n → List (ParitySite m)) → Prop
  | start (bare : P.Bare) : ProjectionHistory P P (fun _ => [])
  | move {X : Cut W D K} {L : Fin n → List (ParitySite m)} {q A c} (prev : ProjectionHistory P X L)
      (act : Light X.L X.S X.G q A c) : ProjectionHistory P (X.refresh act) L
  | push {X Y : Cut W D K} {L : Fin n → List (ParitySite m)} {i} {T : X.L.Round i} {r}
      (prev : ProjectionHistory P X L) (pos : X.Positive) (step : X.Step T Y r) :
      ProjectionHistory P Y (fun v => L v ++ T.sites X.A v)

namespace ProjectionHistory
variable (hist : P.ProjectionHistory X L)
include hist

theorem bare : P.Bare := by
  induction hist with
  | start h => exact h
  | move _ _ ih => exact ih
  | push _ _ _ ih => exact ih

theorem map (v : Fin n) : X.B.f v = ParitySites.project (L v) ∘ id := by
  induction hist with
  | start h => exact funext fun U => congrFun (h.identity (fun _ => U)) v
  | move _ _ ih => exact ih
  | @push B C R i T r prev pos step ih =>
    rw [step.sites,(append_blocks (R v) (T.sites B.A v) id (GateTrack.empty m)).1,← ih]
    rfl

theorem append (R : Fin n → List (ParitySite m)) :
    forestAt (fun v => L v ++ R v) = fun v => (forestAt L v).across (X.B.f v) (R v) := by
  funext v
  rw [hist.map]
  exact (append_blocks _ _ _ _).2

theorem gates : P.GateStack (fun v => (forestAt L v).keys) X := by
  induction hist with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | @push B C R i T r prev pos step ih =>
    rw [prev.append (T.sites B.A)]
    exact .push (ih.mono (fun v _ h => (step.keys_add _ _ _).mpr (.inl h))) step
      (fun v s hs => (step.keys_add _ _ _).mpr (.inr ⟨s,hs,rfl⟩))

theorem local_data :
    (∀ v, X.Locally v (forestAt L v)) ∧
    (∀ v i, (forestAt L v).atSlot i → X.L.marked (v,i)) ∧
    (∀ v i, X.L.marked (v,i) → ∃ p ∈ (forestAt L v).keys, p.2 = fun B => X.B.f v B i) := by
  induction hist with
  | start h =>
    refine ⟨fun v => ?_,fun _ _ ⟨_,_,a⟩ => False.elim a,?_⟩
    · have eq : P.B.f v = id := funext fun B => congrFun (h.identity (fun _ => B)) v
      exact ⟨fun i => P.p (v,i),.start eq (P.payment.fiber v)
        (by rw [← P.B.dom]; exact P.exchange v),fun _ _ => le_rfl⟩
    intro v i a
    obtain ⟨g,hg,_⟩ := a
    simp [h.groups] at hg
  | move _ act ih => exact ⟨fun v => (ih.1 v).refresh act,ih.2⟩
  | @push B C R i T r prev pos step ih =>
    rw [prev.append (T.sites B.A)]
    refine ⟨fun v => step.local_push (ih.1 v) (ih.2.1 v) pos,?_,
      fun v => step.marked_key (ih.2.2 v)⟩
    rintro v j ⟨p,z,h⟩
    rcases (forestAt R v).across_cases _ _ (T.sites_pairwise B.A v) h with
      ⟨s,hs,rfl,_⟩ | ⟨j',w,old,after⟩
    · exact step.site_mark hs
    rcases after with ⟨rfl,_,clear⟩ | ⟨s,hs,_,rfl,_⟩
    · exact step.old_mark_outside (ih.2.1 _ _ ⟨_,_,old⟩) (step.slot_inherits clear)
    exact step.site_mark hs

theorem freeRegular : X.L.FreeRegular X.S X.G X.L.groups := by
  obtain ⟨_,stack⟩ := hist.gates.stack
  exact stack.freeRegular hist.bare.freeRegular

end ProjectionHistory

theorem ProjectionHistory.reset {U V : Position W D K} (hist : P.ProjectionHistory U.cut L)
    (last : V.PriceEndpoint (forestAt R))
    (keep : ∀ v, GateTrack.Retains (R v) (L v)) (score : U.paid = V.paid)
    (pos : U.Positive) : U.PriceTracked (forestAt L) := by
  obtain ⟨loc,slots,marks⟩ := hist.local_data
  refine PriceTracked.of_refs loc slots marks ?_ pos
  intro v
  rw [score]
  exact (keep v).refs (last.refs v)

end TriangleFree.Search.Cut
