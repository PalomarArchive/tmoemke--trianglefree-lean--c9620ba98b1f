-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertTrace
public import TriangleFree.LiveRecovery

@[expose] public section

/-!
Through static cuts the original score is always the final paid
score. Intermediate projections need neither a maximizing active word
nor a choice of center singletons. The recovered word provides those
singletons and satisfies every row above the current cut.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (ones)

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {U V : Assignment n m}
    {T : X.L.Round k} {r : Port n m}

structure Recovered (X Z : Cut W D K) (U : Assignment n m) : Prop where
  peak : ∀ v, MaxWord (D v) (Z.paid v) (U v)
  wires : ∀ p : Port n m, X.B.project U p.1 p.2 = X.B.project U (X.L.wire p).1 (X.L.wire p).2
  single : ∀ g ∈ X.L.groups, ∃! p, p ∈ g ∧ X.B.project U p.1 p.2 = true
  rows : ∀ h ∈ Z.H, h ∉ X.H → ones U h = 1

theorem Stack.same_above (stack : X.Stack Y i) (same : X.B.project U = X.B.project V) :
    Y.B.project U = Y.B.project V ∧ ∀ h ∈ Y.H, h ∉ X.H → ones U h = ones V h := by
  induction stack with
  | start => exact ⟨same,fun _ h e => (e h).elim⟩
  | move _ _ ih => exact ih
  | @push _ _ P Q R _ _ step ih =>
    have eq : Q.B.project U = Q.B.project V := by
      rw [← step.projection,← step.projection,ih.1]
    refine ⟨eq,fun h hh old => ?_⟩
    rw [step.row] at hh
    rcases Finset.mem_insert.mp hh with rfl | earlier
    · have label : R.newRow P.B P.A P.c = R.fresh.image Q.B.frame.lab := by
        rw [step.labels]
        rfl
      rw [label,ones,ones]
      congr 1
      apply Finset.filter_congr
      intro t ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      have live := Q.L.live_mark step.fresh_group hp
      rw [readTest,readTest,Q.B.frame.gate p live,Q.B.frame.reads p live,Q.B.frame.reads p live]
      rw [show Q.B.f p.1 (U p.1) = Q.B.f p.1 (V p.1) from congrFun eq p.1]
    exact ih.2 h earlier old

theorem Stack.append (p : X.Stack Y i) (q : Y.Stack Z j) : X.Stack Z (i+j) := by
  induction q with
  | start => exact p
  | move _ act ih => exact .move ih act
  | push _ step ih => exact .push ih step

/-- At one gate, in a terminal maximizing fiber, reverse just one zero
site of this layer, keeping the other arguments at the cut fixed.
The input includes the singleton conditions on the entire suffix.
This is the only orientation hypothesis used below the newest layer. -/
def Reversible (X : Cut W D K) (T : X.L.Round k) (Y Z : Cut W D K) : Prop :=
  ∀ U, Y.Recovered Z U → ∀ v B, MaxWord (D v) (Z.paid v) B →
    Y.B.f v B = Y.B.project U v → ∀ s ∈ T.sites X.A v,
    Y.B.project U v s.i = false →
    ∃ B', MaxWord (D v) (Z.paid v) B' ∧ X.B.f v B' = flip (X.B.f v B) s.i s.j

end TriangleFree.Search.Cut
