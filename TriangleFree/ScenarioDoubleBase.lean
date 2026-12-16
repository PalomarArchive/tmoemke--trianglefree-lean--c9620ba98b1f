-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleClosest

@[expose] public section

/-! A canonical lift of N relative to M. When their degrees agree the
second copy stays at M. Otherwise it moves to N. Both slack coordinates
use the nested order of the diagonal embedding. -/
namespace TriangleFree.Graph
open DoubleWord
variable {n m : ℕ} (G : Graph n m)

def targeted (M N : Word m) (same : Bool) : DoubleWord n m :=
  pack N (if same then M else N) (slack₀ (G.double N)) (slack₁ (G.double N))

@[simp] theorem first_targeted (M N : Word m) (same : Bool) :
    first (G.targeted M N same) = N := by simp [targeted]

@[simp] theorem second_targeted (M N : Word m) (same : Bool) :
    second (G.targeted M N same) = if same then M else N := by simp [targeted]

@[simp] theorem slack₀_targeted (M N : Word m) (same : Bool) :
    slack₀ (G.targeted M N same) = slack₀ (G.double N) := by simp [targeted]

@[simp] theorem slack₁_targeted (M N : Word m) (same : Bool) :
    slack₁ (G.targeted M N same) = slack₁ (G.double N) := by simp [targeted]

theorem targeted_feasible {M N : Word m} (hm : G.Feasible M) (hn : G.Feasible N)
    (same : Bool) (eq : same = true ↔ G.degree M = G.degree N) :
    G.DoubleFeasible (G.targeted M N same) := by
  constructor
  · simpa only [first_targeted] using hn
  · rw [second_targeted]
    split <;> assumption
  · simpa only [first_targeted,slack,slack₀_targeted,slack₁_targeted] using G.slack_double hn
  · have deg : G.degree (second (G.targeted M N same)) = G.degree N := by
      rw [second_targeted]
      split
      · exact eq.mp (by assumption)
      · rfl
    simpa only [deg,slack,slack₀_targeted,slack₁_targeted] using G.slack_double hn

private theorem nested_unique {u v a b c d e f : Bool}
    (hu : bit v ≤ bit u) (ha : bit b ≤ bit a)
    (s : bit u + bit a = bit c + bit e) (t : bit v + bit b = bit d + bit f)
    (sum : bit u + bit v = bit c + bit d) : c = u ∧ d = v := by
  have le : bit e ≤ 1 := by cases e <;> norm_num [bit]
  have ge : 0 ≤ bit f := by cases f <;> norm_num [bit]
  cases u <;> cases v <;> cases c <;> cases d <;>
    first | exact ⟨rfl,rfl⟩ | (exfalso; norm_num [bit] at hu)
  all_goals norm_num [bit] at sum
  norm_num [bit] at ha s t le ge
  linarith

theorem nested_double (M : Word m) (v : Fin n) :
    bit (slack₁ (G.double M) v) ≤ bit (slack₀ (G.double M) v) := by
  by_cases z : G.degree M v = 0
  · norm_num [double,bit,z]
  simp [double,bit,z]
  split <;> norm_num

theorem targeted_slacks {M N : Word m} {same : Bool} (hm : G.Feasible M)
    {C D : DoubleWord n m} (hc : G.DoubleFeasible C)
    (sp : Split (G.double M) (G.targeted M N same) C D) (fst : first C = M) :
    slack₀ C = slack₀ (G.double M) ∧ slack₁ C = slack₁ (G.double M) := by
  obtain ⟨_,_,a,b⟩ := (split_iff _ _ _ _).mp sp
  rw [slack₀_targeted] at a
  rw [slack₁_targeted] at b
  have both (v : Fin n) : slack₀ C v = slack₀ (G.double M) v ∧
      slack₁ C v = slack₁ (G.double M) v := by
    have tight := hc.tightLeft v
    rw [fst] at tight
    exact nested_unique (G.nested_double M v) (G.nested_double N v) (a v) (b v)
      (add_left_cancel ((G.slack_double hm v).trans tight.symm))
  exact ⟨funext fun v => (both v).1,funext fun v => (both v).2⟩

end TriangleFree.Graph
