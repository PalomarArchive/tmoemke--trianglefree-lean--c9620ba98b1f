-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathRecover
public import TriangleFree.BatchOrder
public import TriangleFree.BatchFee

@[expose] public section

/-!
Record a positive history with a cut available at each row count.
A reset can return to an earlier cut with changed prices. Its path
references persist, so future releases use the same invariant.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {s t : Fin n → GateTrack m}

inductive Ledger (P : Position W D K) : Position W D K → (Fin n → GateTrack m) → Prop
  | start (base : P.Bare) : Ledger P P (fun _ => GateTrack.empty m)
  | next {X Y : Position W D K} {s t : Fin n → GateTrack m}
      (past : Ledger P X s) (part : X.GateStack (fun v => (t v).keys) Y)
      (cont : X.Continues Y) (track : Y.Tracked t)
      (incl : ∀ v, (s v).keys ⊆ (t v).keys)
      (size : Y.H = X.H ∨ ∃ h, Y.H = insert h X.H) : Ledger P Y t

namespace Ledger

theorem base (h : P.Ledger X t) : P.Bare := by
  induction h with
  | start h => exact h
  | next _ _ _ _ _ _ ih => exact ih

theorem track (h : P.Ledger X t) : X.Tracked t := by
  cases h with
  | start h => exact h.tracked
  | next _ _ _ track => exact track

theorem gates (h : P.Ledger X t) : P.GateStack (fun v => (t v).keys) X := by
  induction h with
  | start => exact .start
  | next _ part _ _ incl _ ih => exact (ih.mono incl).append part

theorem extend (h : P.Ledger X s) (path : X.PaidPath Y)
    (size : Y.H = X.H ∨ ∃ a, Y.H = insert a X.H) :
    ∃ t, P.Ledger Y t := by
  obtain ⟨t,part,track,incl⟩ := path.extend_track h.track
  exact ⟨t,.next h part path.continues track incl size⟩

theorem follow (h : P.Ledger X s) (path : X.PaidPath Z) : ∃ t, P.Ledger Z t := by
  induction path with
  | start => exact ⟨_,h⟩
  | switch prev act ih =>
    obtain ⟨_,old⟩ := ih
    exact old.extend (.switch (.start prev.positive prev.witnessed) act) (.inl rfl)
  | move prev tr pos ih =>
    obtain ⟨_,old⟩ := ih
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact old.extend (.move (.start prev.positive prev.witnessed) tr pos) (.inl rfl)
  | insert prev step tr pos ih =>
    obtain ⟨_,old⟩ := ih
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact old.extend (.insert (.start prev.positive prev.witnessed) step tr pos)
      (.inr ⟨_,step.row⟩)

end Ledger
end TriangleFree.Search.Position
