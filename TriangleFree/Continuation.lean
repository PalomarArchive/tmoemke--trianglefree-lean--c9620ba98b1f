-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Fork

@[expose] public section

/-!
The first stage of the search. Either we obtain a terminal history,
or the continuation starts with a positive charge, a genuine first
row and a strict reduction in faults or another contractible cycle.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {W : Wires n m} {F : Table n m ℚ}
    {d π : Port n m → ℝ} {A Z : Assignment n m}

structure Continuation (W : Wires n m) (S : Domain n m) (F : Table n m ℚ)
    (d : Port n m → ℝ) where
  π : Port n m → ℝ
  anti : ∀ p, π (W.rev p) = -π p
  D : Finset (Port n m)
  B : FirstCycle W S (perturb F (d+π)) D
  minimal : MinimalFaults W S F d B.word
  σ : Port n m → ℝ
  fee : ℝ
  paid : B.Paid σ fee
  next : (∃ Y, B.Augmented (perturb F d) (π + σ) fee Y ∧ ¬Agrees W Y) ∨
    Nonempty (B.NextCycle (B.adjusted σ fee))

/-- The selected disagreement may be specified in advance. -/
theorem continue_collision (exchange : ∀ v, Exchange (S v) (F v)) (feas : Feasible W S Z)
    (ind : IndependentOn Finset.univ d) (ready : Ready W S F d A π)
    (minimal : MinimalFaults W S F d A) {r : Port n m}
    {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}
    (collision : (network W S (perturb F (d+π)) A r bad).Collision) :
    Nonempty (Terminal W S (perturb F d)) ∨
      ∃ Q : Continuation W S F d, Q.D = otherFaults W A r ∧ Q.π = π := by
  obtain ⟨B⟩ := first_cycle ind ready minimal exchange collision
  have minB : MinimalFaults W S F d B.word := by
    intro Y ρ ok
    rw [B.count,← count_other (W := W) (A := A) (a := r) bad]
    exact minimal Y ρ ok
  have few : B.Fewest := fun Y hY => minB Y π ⟨ready.anti,hY⟩
  obtain ⟨σ,fee,paid,event⟩ := B.after_first ind ready.anti exchange feas few
  rcases event with ⟨Y,hy⟩ | cyc
  · by_cases done : Agrees W Y
    · exact .inl ⟨hy.terminal done⟩
    exact .inr ⟨⟨π,ready.anti,_,B,minB,σ,fee,paid,.inl ⟨Y,hy,done⟩⟩,rfl,rfl⟩
  exact .inr ⟨⟨π,ready.anti,_,B,minB,σ,fee,paid,.inr cyc⟩,rfl,rfl⟩

/-- No search hypothesis is needed to reach one of these alternatives.
The perturbed objective is fixed throughout the search. -/
theorem first_stage (exchange : ∀ v, Exchange (S v) (F v)) (feas : Feasible W S Z)
    (ind : IndependentOn Finset.univ d) :
    Nonempty (Terminal W S (perturb F d)) ∨ Nonempty (Continuation W S F d) := by
  choose X mem top using fun v =>
    (S v).exists_max_image (perturb F (d+0) v) ⟨_,feas.1 v⟩
  have init : Ready W S F d X 0 := ⟨by simp,fun v => ⟨mem v,top v⟩⟩
  obtain ⟨Y,ρ,ok,small⟩ := minimize_faults init
  by_cases agree : Agrees W Y
  · left
    refine ⟨⟨∅,∅,.start (by simp),ρ,ok.anti,0,by simp,Y,agree,by simp,?_⟩⟩
    rw [priced_perturb]
    exact ok.peak
  obtain ⟨r,bad⟩ := not_forall.mp agree
  obtain ⟨τ,hτ,coll⟩ := small.collision ok exchange feas r bad
  exact (continue_collision exchange feas ind hτ small coll).imp_right fun ⟨Q,_⟩ => ⟨Q⟩

/-- The remaining global obligation. In the first branch of Q.next
a disagreement remains after expansion. The other branch supplies the
second cycle and the data for constructing its row. -/
def FinishAfterFirst (W : Wires n m) (S : Domain n m) (F : Table n m ℚ) : Prop :=
  ∀ d, IndependentOn Finset.univ d → Dual.Generic S (perturb F d) →
    Continuation W S F d → Nonempty (Terminal W S (perturb F d))

theorem resolve_of_continuation (exchange : ∀ v, Exchange (S v) (F v))
    (feas : Feasible W S Z) (solve : FinishAfterFirst W S F) : ResolveCollision W S F := by
  intro d ind generic A minimal disagree forced
  obtain ⟨r,bad⟩ := not_forall.mp disagree
  obtain ⟨ρ,anti,start,collision⟩ := forced r bad
  rcases continue_collision exchange feas ind ⟨anti,start.peak⟩ minimal collision with
    done | ⟨Q,_⟩
  · exact done
  exact solve d ind generic Q

theorem exact_of_continuation (exchange : ∀ v, Exchange (S v) (F v))
    (feas : Feasible W S Z) (solve : FinishAfterFirst W S F) :
    ∃ R A, Dual.Exact W S F R A :=
  exact_of_perturbations (dual_of_collision exchange feas
    (resolve_of_continuation exchange feas solve))

end TriangleFree.Search
