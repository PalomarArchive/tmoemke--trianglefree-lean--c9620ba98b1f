-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveOpening

@[expose] public section

/-!
Test the local opening rule on the latest contraction. If its fee
alone expires then there has been no insertion during this run.
The restored position satisfies the full local rule with the entire
initial history as reserve, regardless of the previous stack depth.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}

theorem Released.opens {B C : Position W D K} {T : B.L.Round k} {r : Port n m}
    (restore : Released (X := B) T C V U) (step : B.Step T C r)
    (tail : C.Suffix V) (sole : V.Sole T.fresh) (same : V.H = X.H) :
    X.Opening a bad X.H V U := by
  refine ⟨restore.positive.mpr sole,restore.witnesses,restore.faults,restore.value,?_,?_⟩
  · intro g hg p hp zero
    have eq : g = T.fresh := by_contra fun ne => (sole g hg ne p hp).ne' zero
    rw [eq,restore.rows]
    obtain ⟨_,_,_,act,rfl,_⟩ := tail
    change T.fresh.image C.B.frame.lab ∉ B.H
    rw [step.labels]
    exact step.new
  intro z h fixed g hg
  have mem := U.B.frame.old g hg
  have sub : U.H ⊆ X.H := by
    rw [restore.rows,← same,tail.rows,step.row]
    exact Finset.subset_insert _ _
  exact .inl (sub mem)

/-- An older untouched group expires, or the latest insertion can be
removed and the complete local opening data are available. The retained
stack gives the original cardinality bound after this release. -/
theorem Stopped.split (stop : P.Stopped X a bad V) (blank : P.L.groups = ∅)
    (path : P.PaidPath X) :
    ∃ (B C : Position W D K) (j : ℕ) (T : B.L.Round j) (r : Port n m),
      P.PaidPath B ∧ B.Step T C r ∧ C.Suffix V ∧
      ((∃ g ∈ T.untouched, ∃ p ∈ g, V.p p = 0) ∨
        ∃ U, Released (X := B) T C V U ∧ X.Opening a bad X.H V U ∧
          U.H.card + 1 = X.H.card ∧ ∃ i, P.Stack U i) := by
  obtain ⟨expired,Y,b,hy,i,k,l,pending,phase,walk,last⟩ := stop
  have ne : l ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := last
    omega
  cases phase with
  | start entry =>
    have full : P.Stopped X a bad V :=
      ⟨expired,X,a,bad,_,_,_,pending,.start entry,walk,last⟩
    obtain ⟨B,C,j,T,r,old,step,tail,openUp,event⟩ := full.top blank
    refine ⟨B,C,j,T,r,old,step,tail,?_⟩
    rcases event with ⟨zero,sole⟩ | hit
    · obtain ⟨U,restore,_⟩ := openUp zero
      have same := walk.trace.suffix.rows
      refine .inr ⟨U,restore,restore.opens step tail sole same,?_,?_⟩
      · rw [restore.rows,← same,tail.rows,step.size]
      obtain ⟨s,st⟩ := old.stack
      obtain ⟨_,_,act,rfl⟩ := restore.actual
      exact ⟨s,.move st act⟩
    exact .inl hit
  | @push Z R U z hz hr _ _ _ j A c act T r prev tr _ _ _ pos _ _ step _ =>
    have old := ((prev.pending path).finish tr pos).switch act
    have ready := step.ready pos (step.witnessed old.witnessed)
    have safe := walk.safe (step.protects_new ready) ne
    refine ⟨_,_,_,_,_,old,step,walk.trace.suffix,.inl ?_⟩
    obtain ⟨g,hg,p,hp,zero⟩ := expired.zero
    rw [walk.trace.layout,step.layout] at hg
    rcases (T.mem_next step.pos).mp hg with eq | untouched
    · subst g
      exact ((safe _ hp).ne' zero).elim
    exact ⟨g,untouched,p,hp,zero⟩

end TriangleFree.Search.Position
