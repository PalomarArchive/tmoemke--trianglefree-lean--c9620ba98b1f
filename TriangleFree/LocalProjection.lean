-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalRetain

@[expose] public section

/-!
Projecting the surviving visits. The replay need not follow live
price motions, and needs no path witnesses. At a positive output,
all references come from the old forest by restriction, even when
the surviving visits were created after some discarded ones.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y V : Position W D K} {L R : Fin n → List (ParitySite m)}
    {t : Fin n → GateTrack m}

def forestAt (L : Fin n → List (ParitySite m)) (v : Fin n) :=
  (GateTrack.empty m).across id (L v)

inductive ProjectionHistory (P : Position W D K) :
    Position W D K → (Fin n → List (ParitySite m)) → Prop
  | start (bare : P.Bare) : ProjectionHistory P P (fun _ => [])
  | move {X : Position W D K} {L : Fin n → List (ParitySite m)} {q A c} (prev : ProjectionHistory P X L)
      (act : Active X.L X.S X.G q A c) : ProjectionHistory P (X.refresh act) L
  | push {X Y : Position W D K} {L : Fin n → List (ParitySite m)} {i} {T : X.L.Round i} {r}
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
  | start h => exact ⟨h.tracked.locally,h.tracked.prices.slots,h.tracked.marked⟩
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

theorem reset (last : V.PriceEndpoint (forestAt R))
    (keep : ∀ v, GateTrack.Retains (R v) (L v)) (score : X.paid = V.paid)
    (pos : X.Positive) : X.PriceTracked (forestAt L) := by
  obtain ⟨loc,slots,marks⟩ := hist.local_data
  refine PriceTracked.of_refs loc slots marks ?_ pos
  intro v
  rw [score]
  exact (keep v).refs (last.refs v)

end ProjectionHistory
end TriangleFree.Search.Position
