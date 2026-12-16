-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchReplayMid
public import TriangleFree.BatchCarry
public import TriangleFree.BatchLower
public import TriangleFree.LiveAccounting

@[expose] public section

/-!
A static cut for an expiration. Its positive prefix need not be a
prefix of the actual paid trajectory. The hypothesis concerns the
stored contraction order and visible tests. It supplies no lifted
assignments, new active choices, or subsequent searches.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P Z V : Position W D K} {R : Family n m} {J : Fin n → List (ParitySite m)}

def SortedCut (P Z : Position W D K) (J : Fin n → List (ParitySite m)) (V : Position W D K) :=
  ∃ Y L, P.ProjectionHistory Y L ∧ Y.GateStack (fun v => (forestAt J v).keys) Z ∧
    (∀ v, GateTrack.Retains (J v) (L v)) ∧ (∀ a ∈ Y.H, 0 < V.payment.fee a) ∧
    (∀ a ∈ Z.H, a ∉ Y.H → V.payment.fee a = 0)

theorem Stack.universal (h : X.Stack Z k) : X.GateStack (fun _ => Finset.univ) Z := by
  induction h with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ step ih => exact .push ih step (fun _ _ _ => Finset.mem_univ _)

def Recorded (P X : Position W D K) (R : Family n m) :=
  X.FundedRows ∧ R ⊆ X.H ∧ Lower R X ∧ ∃ L, P.Replay X L

theorem Recorded.initial (base : P.Bare) : P.Recorded P P.H :=
  ⟨by simp [FundedRows,base.empty],Finset.Subset.refl _,fun _ h _ _ _ => h,
    _,.start base⟩

theorem Recorded.follow (h : P.Recorded X R) (path : X.PaidPath Y) : P.Recorded Y Y.H := by
  obtain ⟨full,_,_,L,replay⟩ := h
  obtain ⟨J,next,_⟩ := replay.follow path
  exact ⟨path.funded_from full,Finset.Subset.refl _,fun _ ha _ _ _ => ha,J,next⟩

theorem Recorded.stacked (h : P.Recorded X R) : X.Stacked := by
  obtain ⟨_,_,_,_,replay⟩ := h
  obtain ⟨i,st⟩ := replay.static.gates.stack
  exact ⟨P,i,replay.static.bare,st⟩

end TriangleFree.Search.Position
