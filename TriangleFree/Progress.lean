-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Charge
public import TriangleFree.ManyAdvance
public import TriangleFree.ManyHit

@[expose] public section

/-!
Select a largest attained set of reached ports at positive charge.
If no structural event is present, one more simultaneous price step
preserves the current maximizing words and strictly enlarges this set
or itself supplies the event.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {G : Table n m ℝ}
    {D : Finset (Port n m)} (B : FirstCycle W S G D) {Z : Assignment n m}

theorem adjusted_add (σ τ : Port n m → ℝ) (fee t : ℝ) :
    (fun v => adjust (B.adjusted σ fee v) (B.C.firstPrice τ t v)) =
      B.adjusted (σ + τ) (fee + t) := by
  funext v X
  simp only [adjusted,adjust,B.C.first_payment,priceScore,Pi.add_apply,add_mul,
    Finset.sum_add_distrib]
  ring

noncomputable def reachedSet (H : Table n m ℝ) : Finset (Port n m) := by
  classical
  exact Finset.univ.filter (B.reached H)

@[simp] theorem mem_reachedSet (H : Table n m ℝ) (p : Port n m) :
    p ∈ B.reachedSet H ↔ B.reached H p := by
  classical
  simp [reachedSet]

/-- Although the prices are real, only finitely many sets of ports
can occur. We maximize their cardinality over attained choices. -/
theorem largest_paid {σ : Port n m → ℝ} {fee : ℝ} (init : B.Paid σ fee) :
    ∃ ρ a, B.Paid ρ a ∧ ∀ τ t, B.Paid τ t →
      (B.reachedSet (B.adjusted τ t)).card ≤ (B.reachedSet (B.adjusted ρ a)).card := by
  classical
  let choices := Finset.univ.filter fun T =>
    ∃ τ t, B.Paid τ t ∧ B.reachedSet (B.adjusted τ t) = T
  have mem : B.reachedSet (B.adjusted σ fee) ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,σ,fee,init,rfl⟩
  obtain ⟨T,ht,best⟩ := choices.exists_max_image Finset.card ⟨_,mem⟩
  obtain ⟨ρ,a,paid,rfl⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨ρ,a,paid,fun τ t h =>
    best _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ,t,h,rfl⟩)⟩

/-- At positive charge we reach a crossing or a hit with no crossing.
The new prices vanish on every port of the contracted cycle. -/
theorem paid_event (feas : Feasible W S Z) (few : B.Fewest) :
    ∃ σ fee, B.Paid σ fee ∧
      (B.crossing (B.adjusted σ fee) ∨
        (¬ B.crossing (B.adjusted σ fee) ∧ B.hit (B.adjusted σ fee))) := by
  obtain ⟨ρ,a,init⟩ := B.initial_charge feas few
  obtain ⟨σ,fee,paid,best⟩ := B.largest_paid init
  by_cases clear : B.crossing (B.adjusted σ fee)
  · exact ⟨σ,fee,paid,.inl clear⟩
  by_cases miss : B.hit (B.adjusted σ fee)
  · exact ⟨σ,fee,paid,.inr ⟨clear,miss⟩⟩
  obtain ⟨τ,t,ht,anti,zero,advance⟩ := B.many_advance (B.adjusted σ fee) feas
    (B.adjusted_exchange σ fee) paid.keep clear miss
  dsimp only at advance
  rw [B.adjusted_add] at advance
  obtain ⟨top,keep,event⟩ := advance
  have next : B.Paid (σ+τ) (fee+t) := by
    refine ⟨add_pos paid.pos ht,?_,?_,?_⟩
    · intro p
      simp only [Pi.add_apply,paid.skew,anti,neg_add]
    · intro i
      simp [(paid.frozen i).1,(paid.frozen i).2,(zero i).1,(zero i).2]
    · rw [← B.adjusted_add]
      exact top
  refine ⟨_,_,next,?_⟩
  by_cases cross : B.crossing (B.adjusted (σ+τ) (fee+t))
  · exact .inl cross
  refine Or.inr ⟨cross,?_⟩
  rcases event.resolve_left cross with hit | ⟨p,new,old⟩
  · exact hit
  have sub : B.reachedSet (B.adjusted σ fee) ⊂ B.reachedSet (B.adjusted (σ+τ) (fee+t)) :=
    ⟨fun q h => (B.mem_reachedSet _ _).mpr (keep q ((B.mem_reachedSet _ _).mp h)),
      fun rev => old ((B.mem_reachedSet _ p).mp (rev ((B.mem_reachedSet _ p).mpr new)))⟩
  exact ((Finset.card_lt_card sub).not_ge (best _ _ next)).elim

end TriangleFree.Search.FirstCycle
