-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchReorder

@[expose] public section

/-!
When a recorded history has no positive fee after a zero fee,
its own surviving prefix provides a static cut. Otherwise there
is a witness with both fees evaluated at the same endpoint.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P Z V : Position W D K} {J : Fin n → List (ParitySite m)}

theorem ProjectionHistory.split (hist : P.ProjectionHistory Z J)
    (nn : ∀ a ∈ Z.H, 0 ≤ V.payment.fee a) :
    P.SortedCut Z J V ∨ P.Inverted (fun v => (forestAt J v).keys) Z V := by
  induction hist with
  | start bare =>
    exact .inl ⟨P,_,.start bare,.start,fun _ => .refl _,by simp [bare.empty],
      fun _ ha no => (no ha).elim⟩
  | move _ act ih =>
    rcases ih nn with ⟨X,L,past,post,sub,early,late⟩ | inv
    · exact .inl ⟨X,L,past,.move post act,sub,early,late⟩
    exact .inr (inv.append (.move .start act))
  | @push Y Z L i T r prev paid step ih =>
    let R := fun v => L v ++ T.sites Y.A v
    have inc (v) : (forestAt L v).keys ⊆ (forestAt R v).keys := by
      unfold R
      rw [prev.append (T.sites Y.A)]
      exact fun _ h => (step.keys_add _ _ _).mpr (.inl h)
    have last : Y.GateStack (fun v => (forestAt R v).keys) Z := by
      unfold R
      rw [prev.append (T.sites Y.A)]
      exact .push .start step (fun v s hs => (step.keys_add _ _ _).mpr (.inr ⟨s,hs,rfl⟩))
    have mem : T.newRow Y.B Y.A Y.c ∈ Z.H := by rw [step.row]; exact Finset.mem_insert_self _ _
    rcases (nn _ mem).eq_or_lt with zero | pos
    · rcases ih (fun _ ha => nn _ (last.subset ha)) with ⟨X,H,past,post,sub,early,late⟩ | inv
      · refine .inl ⟨X,H,past,(post.mono inc).append last,fun v =>
          (GateTrack.Retains.suffix _ _).trans (sub v),early,fun a ha no => ?_⟩
        rw [step.row] at ha
        rcases Finset.mem_insert.mp ha with rfl | old
        · exact zero.symm
        exact late a old no
      exact .inr ((inv.mono inc).append last)
    by_cases old : ∃ a ∈ Y.H, V.payment.fee a = 0
    · exact .inr ⟨Y,prev.gates.mono inc,last,old,_,mem,step.new,pos⟩
    refine .inl ⟨Z,R,.push prev paid step,.start,fun _ => .refl _,fun a ha => ?_,
      fun _ ha no => (no ha).elim⟩
    have le := nn a ha
    rw [step.row] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact pos
    exact lt_of_le_of_ne le (fun e => old ⟨_,ha,e.symm⟩)

end TriangleFree.Search.Position
