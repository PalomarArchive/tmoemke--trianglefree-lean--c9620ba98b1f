-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DecodeGate
public import TriangleFree.LiveBare

@[expose] public section

/-!
Test whether zero charges form a suffix of the recorded history.
Failure supplies a cut with both a zero charge before the cut and
a strictly positive charge after it, evaluated at the same endpoint.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {π : Fin n → Finset (GateKey m)}

def Inverted (P : Position W D K) (π : Fin n → Finset (GateKey m))
    (Z V : Position W D K) : Prop :=
  ∃ X, P.GateStack π X ∧ X.GateStack π Z ∧ (∃ a ∈ X.H, V.payment.fee a = 0) ∧
    ∃ a ∈ Z.H, a ∉ X.H ∧ 0 < V.payment.fee a

theorem Inverted.append (inv : P.Inverted π Y V) (tail : Y.GateStack π Z) :
    P.Inverted π Z V := by
  obtain ⟨X,path,post,zero,a,ha,rest⟩ := inv
  exact ⟨X,path,post.append tail,zero,a,tail.subset ha,rest⟩

theorem GateStack.order (path : P.GateStack π Z) (base : P.Bare)
    (nonneg : ∀ a ∈ Z.H, 0 ≤ V.payment.fee a) :
    (∃ X, P.GateStack π X ∧ X.GateStack π Z ∧ (∀ a ∈ X.H, 0 < V.payment.fee a) ∧
      (∀ a ∈ Z.H, a ∉ X.H → V.payment.fee a = 0)) ∨ P.Inverted π Z V := by
  induction path with
  | start =>
    exact .inl ⟨P,.start,.start,by simp [base.empty],fun _ ha no => (no ha).elim⟩
  | move _ act ih =>
    rcases ih nonneg with ⟨X,path,tail,early,late⟩ | inv
    · exact .inl ⟨X,path,.move tail act,early,late⟩
    exact .inr (inv.append (.move .start act))
  | @push k Y Z T r prev step keys ih =>
    have last : Y.GateStack π Z := .push .start step keys
    have mem : T.newRow Y.B Y.A Y.c ∈ Z.H := by rw [step.row]; exact Finset.mem_insert_self _ _
    rcases (nonneg _ mem).eq_or_lt with zero | pos
    · rcases ih (fun _ ha => nonneg _ (last.subset ha)) with ⟨X,path,tail,early,late⟩ | inv
      · refine .inl ⟨X,path,tail.append last,early,fun a ha no => ?_⟩
        rw [step.row] at ha
        rcases Finset.mem_insert.mp ha with rfl | old
        · exact zero.symm
        exact late a old no
      exact .inr (inv.append last)
    by_cases old : ∃ a ∈ Y.H, V.payment.fee a = 0
    · exact .inr ⟨Y,prev,last,old,_,mem,step.new,pos⟩
    refine .inl ⟨Z,prev.append last,.start,fun a ha => ?_,fun _ ha no => (no ha).elim⟩
    have le := nonneg a ha
    rw [step.row] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact pos
    exact lt_of_le_of_ne le (fun e => old ⟨_,ha,e.symm⟩)

end TriangleFree.Search.Position
