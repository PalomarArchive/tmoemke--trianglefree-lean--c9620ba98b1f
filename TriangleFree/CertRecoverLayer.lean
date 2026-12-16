-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertRecovery
public import TriangleFree.CertLift

@[expose] public section

/-!
Undo one certified layer. A selected mark fixes one site of the
cycle. All remaining orientations are realized by reversals at the
original gate, preserving the terminal score and the rows above.
-/
namespace TriangleFree.Search.Cut.Step
open TriangleFree.Dual
open TriangleFree.Search.Position (ones_eq_one)

variable {n m k i : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {U B : Assignment n m}
    {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    (rev : X.Reversible T Y Z) (recov : Y.Recovered Z U)

include step rev recov

theorem recover_layer (above : Y.Stack Z i) :
    ∃ V, X.Recovered Z V ∧ Y.B.project V = Y.B.project U ∧ Z.B.project V = Z.B.project U := by
  have single := recov.single _ step.fresh_group
  obtain ⟨p,hp,on⟩ := single.exists
  obtain ⟨j,part⟩ := T.mem_fresh.mp hp
  obtain ⟨b,orient⟩ := step.orient_hit (Y.B.project U) (X.B.project U) j
  have maps := step.unwrap_single orient part on single (step.projection U)
  have fixed (v) (s) (hs : s ∈ T.sites X.A v) (yes : Y.B.project U v s.i = true) :
      X.B.project U v s.i = realBits b v s.i := by
    obtain ⟨i,l,_,_⟩ := T.mem_sites X.A hs
    have eq := single.unique ⟨T.fresh_of_left l,yes⟩ ⟨hp,on⟩
    have mem : p ∈ T.groupPart i := by rw [T.group_real l,Finset.mem_singleton]; exact eq.symm
    have e : i = j := by
      by_contra ne
      exact Finset.disjoint_left.mp (T.group_apart i j ne) mem part
    subst i
    have first := orient.start
    rw [l] at first
    exact first.symm
  choose V peak projects using step.orient_fixed_fiber recov.peak (rev U recov) maps fixed
  have proj : X.B.project V = realBits b := funext projects
  have eq : Y.B.project V = Y.B.project U := by rw [← step.projection,proj,maps]
  obtain ⟨same,rows⟩ := above.same_above eq
  refine ⟨V,⟨peak,?_,?_,?_⟩,eq,same⟩
  · intro a
    rw [proj]
    exact not_ne_iff.mp fun fault => (step.unwrap_faults orient a).1.mp fault (recov.wires a)
  · intro g hg
    rw [proj]
    obtain ⟨s,⟨hs,bit⟩,uniq⟩ := step.center_recovered orient part recov.single on g hg
    have agree (a : Port n m) (ha : a ∈ g) : realBits b a.1 a.2 = b (.inr a) :=
      agrees_old_marks orient _ ⟨g,hg,ha⟩
    exact ⟨s,⟨hs,(agree _ hs).trans bit⟩,fun a h => uniq a ⟨h.1,(agree _ h.1).symm.trans h.2⟩⟩
  intro h hh old
  by_cases later : h ∈ Y.H
  · rw [step.row] at later
    have label : h = T.fresh.image Y.B.frame.lab := by
      rw [step.labels]
      exact (Finset.mem_insert.mp later).resolve_right old
    have unique : ∃! q, q ∈ T.fresh ∧ Y.B.project V q.1 q.2 = true := by rw [eq]; exact single
    rw [label,ones_eq_one]
    exact Y.B.frame.live_one step.fresh_group unique
  exact (rows h hh later).trans (recov.rows h hh later)

end TriangleFree.Search.Cut.Step
