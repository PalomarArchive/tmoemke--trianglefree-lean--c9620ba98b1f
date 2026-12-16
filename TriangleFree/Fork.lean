-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Progress
public import TriangleFree.Repaired
public import TriangleFree.Center
public import TriangleFree.Stem

@[expose] public section

/-!
The outcome after paying the first center. It is important to allow a
second cycle away from the center. A return to a single mark may move
the root to an exterior wire before a cycle is reached.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G K : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} {π σ : Port n m → ℝ} {fee : ℝ} (B : FirstCycle W S G D)

theorem augment_one (eq : priced K ∅ π 0 = G)
    (anti : ∀ p, π (W.rev p) = -π p) (ex : ∀ v, Exchange (S v) (K v))
    (paid : B.Paid σ fee) {U : Assignment n m}
    (hu : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (U v))
    (marks : ∃! j, U (B.C.left j).1 (B.C.left j).2 = true)
    (rest : ∀ z, B.outside z → z ∈ faults W U → z ∈ D) :
    ∃ Y, B.Augmented K (π + σ) fee Y := by
  have lift := B.C.first_paid_lift B.word B.same S K π σ fee paid.frozen
  rw [eq] at lift
  obtain ⟨Y,hy,proj,sub⟩ := lift B.start.peak B.turns paid.keep B.single paid.pos ex U hu
    marks D rest
  exact ⟨Y,fun p => by simp only [Pi.add_apply,anti,paid.skew,neg_add],paid.pos,hy,
    B.C.first_one B.word B.same Y (by rw [proj]; exact marks),sub⟩

/-- All other disagreements are exterior targets. The selected mark
agrees unless it is the root of the new cycle. -/
structure NextCycle (H : Table n m ℝ) where
  U : Assignment n m
  peak : ∀ v, MaxWord (B.dom v) (H v) (U v)
  i : Fin B.k
  a : Port n m ⊕ Fin B.k
  trace : ClosedCycle B.centerMate (B.edges H U i) (B.bits U i) a
  others : ∀ z, B.bits U i z ≠ B.bits U i (B.centerMate z) →
    z ≠ a → z ≠ B.centerMate a → ∃ p, z = .inl p ∧ B.outside p ∧ p ∈ D

section
variable {F : Table n m ℚ} {d : Port n m → ℝ} (B : FirstCycle W S (perturb F (d+π)) D)
    (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (exchange : ∀ v, Exchange (S v) (F v))

include ind anti exchange

/-- A crossing between different marks closes through the selected
center. At the same mark the shortest return either ends at a free
argument or leads to a cycle rooted on an ordinary wire. -/
theorem crossing_cases (paid : B.Paid σ fee) (cross : B.crossing (B.adjusted σ fee)) :
    (∃ Y, B.Augmented (perturb F d) (π + σ) fee Y) ∨
      Nonempty (B.NextCycle (B.adjusted σ fee)) := by
  let H := B.adjusted σ fee
  obtain ⟨i,j,l,leg⟩ := B.contact H paid.keep cross
  by_cases same : j = i
  · subst j
    obtain ⟨U,hu,marks,rest⟩ :=
      B.same_mark_at H (B.adjusted_exchange σ fee) paid.keep leg
    rcases rest with done | ⟨a,k,off,bad,other,walk⟩
    · exact .inl (B.augment_one (priced_perturb _ _ _) anti (exchange_perturb _ _ exchange)
        paid hu ⟨i,by simp [marks],fun j hj => by simpa [marks] using hj⟩ done)
    have gen := B.bits_generic ind anti paid.skew paid.frozen hu i
    have root : B.bits U i (.inl a) ≠ B.bits U i (B.centerMate (.inl a)) := by
      rw [B.centerMate_outside off]
      exact bad
    have leg' := B.bits_leg H U i walk
    rw [← B.centerMate_outside off] at leg'
    obtain ⟨c⟩ := closed_cycle B.centerMate_inv (B.edges_symm H U i)
      (B.edges_ne H U i) gen root leg'
    exact .inr ⟨U,hu,i,_,c,B.bits_target U i (fun j => by simp [marks]) off other⟩
  obtain ⟨bad,w⟩ := B.through_center H same leg
  have gen := B.bits_generic ind anti paid.skew paid.frozen paid.keep i
  obtain ⟨c⟩ := closed_cycle (a := Sum.inl (B.C.left i)) B.centerMate_inv (B.edges_symm H B.current i)
    (B.edges_ne H B.current i) gen bad w
  refine .inr ⟨B.current,paid.keep,i,_,c,?_⟩
  intro z hz ne ne'
  rw [B.centerMate_mark] at ne'
  exact (((B.center_faults i z).mp hz).resolve_left ne).resolve_left ne'

/-- Unconditional progress from the minimum-disagreement first cycle.
No bound on the number of visits to a real gate enters the statement. -/
theorem after_first {Z : Assignment n m} (feas : Feasible W S Z) (few : B.Fewest) :
    ∃ σ fee, B.Paid σ fee ∧ ((∃ Y, B.Augmented (perturb F d) (π + σ) fee Y) ∨
      Nonempty (B.NextCycle (B.adjusted σ fee))) := by
  obtain ⟨σ,fee,paid,event⟩ := B.paid_event feas few
  refine ⟨σ,fee,paid,?_⟩
  rcases event with cross | ⟨clear,hit⟩
  · exact B.crossing_cases ind anti exchange paid cross
  obtain ⟨Y,hy⟩ := B.repair_paid (priced_perturb _ _ _) anti (exchange_perturb _ _ exchange)
    paid clear hit
  exact .inl ⟨Y,hy.toAugmented⟩

end
end TriangleFree.Search.FirstCycle
