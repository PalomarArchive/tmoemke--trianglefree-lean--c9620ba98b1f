-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertOrient
public import TriangleFree.CertTrace

@[expose] public section

/-!
The orientation preserves every prescribed exterior bit. It recovers
all ordinary wires of the cycle and the full word at the next cut.
-/
namespace TriangleFree.Search.Cut.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {T : X.L.Round k} {r s : Port n m} {j : Fin k}
    {U V : Assignment n m} {b : Port n m ⊕ Port n m → Bool}

def realBits (b : Port n m ⊕ Port n m → Bool) : Assignment n m := fun v a => b (.inl (v,a))

variable (step : X.Step T Y r)
include step

theorem unwrap_single (orient : Unwound (X := X) T U V j b)
    (part : s ∈ T.groupPart j) (onMark : U s.1 s.2 = true)
    (single : ∃! p, p ∈ T.fresh ∧ U p.1 p.2 = true)
    (proj : T.project X.A V = U) : T.project X.A (realBits b) = U := by
  funext v a
  by_cases off : T.away (v,a)
  · exact (T.project_outside X.A (realBits b) (v,a) off).trans (orient.outside _ off)
  obtain ⟨i,u,w,hl,hr,pair⟩ := step.meets_trace off
  obtain ⟨left,right⟩ := T.project_pair X.A step.allowed.gate (realBits b) i hl hr
  rcases pair with rfl | rfl
  · have eq := orient.parity i
    rw [hl,hr] at eq
    refine left.trans (eq.trans ?_)
    by_cases chosen : i = j
    · subst j
      rw [T.group_real hl,Finset.mem_singleton] at part
      rw [decide_eq_true rfl]
      subst s
      exact onMark.symm
    rw [decide_eq_false chosen]
    symm
    apply Bool.eq_false_iff.mpr
    intro bit
    have same := single.unique ⟨T.fresh_of_left hl,bit⟩
      ⟨T.mem_fresh.mpr ⟨j,part⟩,onMark⟩
    exact Finset.disjoint_left.mp (T.group_apart i j chosen)
      (by rw [T.group_real hl,Finset.mem_singleton]; exact same.symm) part
  have erased := (T.project_pair X.A step.allowed.gate V i hl hr).2
  rw [proj] at erased
  exact right.trans erased.symm

theorem unwrap_faults (orient : Unwound (X := X) T U V j b) (p : Port n m) :
    (realBits b p.1 p.2 ≠ realBits b (X.L.wire p).1 (X.L.wire p).2 ↔
      U p.1 p.2 ≠ U (Y.L.wire p).1 (Y.L.wire p).2) ∧
    (realBits b p.1 p.2 ≠ realBits b (X.L.wire p).1 (X.L.wire p).2 →
      realBits b p.1 p.2 = U p.1 p.2) := by
  by_cases off : T.away p
  · have eq : Y.L.wire p = X.L.wire p := by
      rw [step.layout]
      exact ite_eq_left off
    have same (q) (away : T.away q) : realBits b q.1 q.2 = U q.1 q.2 :=
      orient.outside _ away
    rw [eq,same p off,same _ ((T.away_wire p).mpr off)]
    simp
  have eq : Y.L.wire p = p := by
    rw [step.layout]
    exact ite_eq_right off
  have ok : realBits b p.1 p.2 = realBits b (X.L.wire p).1 (X.L.wire p).2 := by
    by_cases marked : X.L.marked p
    · rw [X.L.marked_fixed marked]
    have same := orient.connects _ off
    rw [Layout.mate,ite_eq_right marked] at same
    exact same
  simp [eq,ok]

end TriangleFree.Search.Cut.Step

namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {T : X.L.Round k} {r : Port n m}
    {q : Port n m → ℝ} {A U : Assignment n m} {c : Port n m → Bool}

structure Reopened (T : X.L.Round k) (Y : Cut W D K)
    (U : Assignment n m) (c : Port n m → Bool)
    (B : Assignment n m) (f : Port n m → Bool) : Prop where
  projected : T.project X.A B = U
  exterior : ∀ p : Port n m, T.away p → B p.1 p.2 = U p.1 p.2
  ordinary : ∀ p : Port n m, B p.1 p.2 ≠ B (X.L.wire p).1 (X.L.wire p).2 ↔
    U p.1 p.2 ≠ U (Y.L.wire p).1 (Y.L.wire p).2
  single : ∀ g ∈ X.L.groups, ∃! a, a ∈ g ∧ f a = true
  kept : ∀ g ∈ T.untouched, ∀ a ∈ g, f a = c a
  restored : ∀ g ∈ X.L.groups, g ∉ T.untouched → ∀ a ∈ g, B a.1 a.2 = f a

end TriangleFree.Search.Cut
