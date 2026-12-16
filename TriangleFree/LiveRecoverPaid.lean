-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverStack
public import TriangleFree.LiveTopHistory

@[expose] public section

/-!
For a completed paid history, the latest round is reversible with no
extra hypothesis. A failure of exact recovery therefore locates an
earlier paid insertion and a missing single-gate orientation in the
terminal maximizing family. There is at least one later insertion.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Position W D K}

namespace PaidPath

theorem reversible_below (hist : P.PaidPath X) (above : X.Stack Z i) (hi : 0 < i)
    (law : ∀ (B C : Position W D K) (j : ℕ) (T : B.L.Round j) (r : Port n m) (l : ℕ),
      P.PaidPath B → B.Step T C r → C.Stack Z l → 0 < l → B.Reversible T C Z) :
    ∃ a, P.ReversibleStack Z X a := by
  induction hist generalizing i with
  | start => exact ⟨_,.start⟩
  | @switch Y _ _ _ act ih =>
    have link : Y.Stack (Y.refresh act) 0 := .move .start act
    obtain ⟨a,prev⟩ := ih (link.append above) (by omega)
    exact ⟨a,.move prev act⟩
  | @move Y U _ _ tr _ ih =>
    have link : Y.Stack U 0 := tr.stack .start
    obtain ⟨a,prev⟩ := ih (link.append above) (by omega)
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact ⟨a,.move prev act⟩
  | @insert Y V U j k T r old step tr _ ih =>
    have link : V.Stack U 0 := tr.stack .start
    have push : Y.Stack V 1 := .push .start step
    have rev := law Y V j T r _ old step (link.append above) (by omega)
    obtain ⟨a,prev⟩ := ih (push.append (link.append above)) (by omega)
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact ⟨a+1,.move (.push prev step rev) act⟩

theorem reversible (hist : P.PaidPath Z)
    (law : ∀ (B C : Position W D K) (j : ℕ) (T : B.L.Round j) (r : Port n m) (l : ℕ),
      P.PaidPath B → B.Step T C r → C.Stack Z l → 0 < l → B.Reversible T C Z) :
    ∃ i, P.ReversibleStack Z Z i := by
  rcases hist.latest with empty | ⟨X,Y,j,T,r,old,step,s⟩
  · obtain ⟨_,_,_,act,rfl,_⟩ := empty
    exact ⟨0,.move .start act⟩
  obtain ⟨_,_,_,act,rfl,path⟩ := s
  have above : X.Stack (Y.refresh act) 1 := .move (.push .start step) act
  obtain ⟨i,prev⟩ := old.reversible_below above Nat.one_pos law
  exact ⟨i+1,ReversibleStack.newest act prev step path hist.positive⟩

theorem recover_or_obstruction (hist : P.PaidPath Z) (agree : Z.Aligned)
    (empty : P.H = ∅) (idProj : ∀ V, P.B.project V = V) (wire : P.L.wire = W.rev) :
    (∃ V, Z.B.project V = Z.A ∧ Feasible W D V ∧ Z.value = eval V K ∧ Dual.Exact W D K Z.H V) ∨
    ∃ (X Y : Position W D K) (j : ℕ) (T : X.L.Round j) (r : Port n m) (i : ℕ),
      P.PaidPath X ∧ X.Step T Y r ∧ Y.Stack Z i ∧ 0 < i ∧ ¬X.Reversible T Y Z := by
  by_cases law : ∀ (B C : Position W D K) (j : ℕ) (T : B.L.Round j) (r : Port n m) (l : ℕ),
      P.PaidPath B → B.Step T C r → C.Stack Z l → 0 < l → B.Reversible T C Z
  · obtain ⟨i,stack⟩ := hist.reversible law
    exact .inl (stack.exact agree empty idProj wire)
  push Not at law
  exact .inr law

theorem exact_small (hist : P.PaidPath Z) (agree : Z.Aligned)
    (empty : P.H = ∅) (idProj : ∀ V, P.B.project V = V) (wire : P.L.wire = W.rev)
    (small : Z.H.card ≤ 1) :
    ∃ V, Z.B.project V = Z.A ∧ Feasible W D V ∧ Z.value = eval V K ∧ Dual.Exact W D K Z.H V := by
  rcases hist.recover_or_obstruction agree empty idProj wire with ok |
      ⟨_,_,_,_,_,_,_,step,st,lt,_⟩
  · exact ok
  rw [st.accounting.2,step.size] at small
  omega

end PaidPath
end TriangleFree.Search.Position
