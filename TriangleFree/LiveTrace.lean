-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveEvent
public import TriangleFree.LiveBase

@[expose] public section

/-!
Between structural events each motion retains the same real words,
singleton choices, layout and stored system. A trace stops as soon
as one or more centers vanish. This keeps the preceding price segment
available for expansion.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {Y Z : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {d : Port n m → ℝ} {t : ℝ}

/-- The length counts price segments, including a final segment
ending at a vanishing charge. All proper positive-length prefixes
finish with strictly positive charges. -/
inductive Trace (X : Position W D K) : Position W D K → ℕ → Prop
  | start : Trace X X 0
  | extend {Y : Position W D K} {i : ℕ} {d : Port n m → ℝ} {t : ℝ}
      (prev : Trace X Y i) (positive : i ≠ 0 → Y.Positive) (seg : Y.LiveSegment d t) :
      Trace X (Y.refresh (seg.keep t seg.positive.le le_rfl)) (i+1)

namespace Trace
variable {X} (tr : X.Trace Y k)
include tr

theorem as_refresh : ∃ q, ∃ act : Active X.L X.S X.G q X.A X.c, Y = X.refresh act := by
  induction tr with
  | start => exact ⟨X.p,X.now,rfl⟩
  | extend _ _ seg ih =>
    obtain ⟨q,act,rfl⟩ := ih
    exact ⟨_,seg.keep _ seg.positive.le le_rfl,rfl⟩

theorem layout : Y.L = X.L := by
  obtain ⟨_,_,rfl⟩ := tr.as_refresh
  rfl

theorem bits : Y.bits = X.bits := by
  obtain ⟨_,_,rfl⟩ := tr.as_refresh
  rfl

theorem assignment : Y.A = X.A ∧ Y.c = X.c := by
  obtain ⟨_,_,rfl⟩ := tr.as_refresh
  exact ⟨rfl,rfl⟩

theorem same_targets (a : Port n m ⊕ Port n m) (h : X.bits a ≠ X.bits (X.L.mate a)) :
    ∃ hy : Y.bits a ≠ Y.bits (Y.L.mate a), (Y.net a hy).Target = (X.net a h).Target := by
  obtain ⟨_,_,rfl⟩ := tr.as_refresh
  exact ⟨h,rfl⟩

theorem stack {i : ℕ} (prev : Z.Stack X i) : Z.Stack Y i := by
  obtain ⟨_,act,rfl⟩ := tr.as_refresh
  exact .move prev act

theorem descent : Y.value ≤ X.value ∧ (k ≠ 0 → Y.value < X.value) := by
  induction tr with
  | start => exact ⟨le_rfl,fun h => (h rfl).elim⟩
  | extend _ _ seg ih =>
    rw [seg.descent _ seg.positive.le le_rfl]
    have lt := (sub_lt_self _ seg.positive).trans_le ih.1
    exact ⟨lt.le,fun _ => lt⟩

theorem zero (h : k = 0) : Y = X := by
  subst k
  cases tr
  rfl

theorem witnessed (wit : X.Witnessed) : Y.Witnessed := by
  cases tr with
  | start => exact wit
  | extend _ _ seg => exact seg.witnessed _ seg.positive.le le_rfl

end Trace

theorem next_ready (ready : X.Ready a bad) (seg : X.LiveSegment d t) (keep : ¬X.Vanishing d t) :
    (X.refresh (seg.keep t seg.positive.le le_rfl)).Ready a bad ∧
    (X.refresh (seg.keep t seg.positive.le le_rfl)).Positive := by
  have pos := not_not.mp (mt seg.endpoint.mpr keep)
  exact ⟨⟨seg.witnessed _ seg.positive.le le_rfl,ready.faulty,
    fun g hg p hp zero => ((pos p ⟨g,hg,hp⟩).ne zero.symm).elim⟩,pos⟩

def Expires (a : Port n m ⊕ Port n m) (Y : Position W D K) (k : ℕ) :=
  ∃ (Z : Position W D K) (i : ℕ) (hz : Z.bits a ≠ Z.bits (Z.L.mate a))
      (d : Port n m → ℝ) (t : ℝ) (seg : Z.LiveSegment d t),
    X.Trace Z i ∧ Z.Quiet a hz ∧ Z.Vanishing d t ∧
    Y = Z.refresh (seg.keep t seg.positive.le le_rfl) ∧ k = i+1

def Outcome (a : Port n m ⊕ Port n m) (Y : Position W D K) (k : ℕ) :=
  (∃ hy : Y.bits a ≠ Y.bits (Y.L.mate a), Y.Ready a hy ∧ (k ≠ 0 → Y.Positive) ∧
    ((Y.net a hy).Collision ∨ (¬(Y.net a hy).Collision ∧ (Y.net a hy).Hit))) ∨
  X.Expires a Y k

theorem expires_not_positive (ex : X.Expires a Y k) : ¬Y.Positive := by
  obtain ⟨_,_,_,_,_,seg,_,_,vanish,rfl,_⟩ := ex
  exact seg.endpoint.mp vanish

theorem at_event (ready : X.Ready a bad) (no : ¬X.Quiet a bad) :
    (X.net a bad).Collision ∨ (¬(X.net a bad).Collision ∧ (X.net a bad).Hit) := by
  by_cases clear : (X.net a bad).Collision
  · exact .inl clear
  exact .inr ⟨clear,by_contra fun miss => no ⟨ready,clear,miss⟩⟩

end TriangleFree.Search.Position
