-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.History
public import TriangleFree.HitResult
public import TriangleFree.Advance

@[expose] public section

/-! Reduction to a collision at minimum disagreement.
Only the achieved sets of ports enter the two extremal choices. No
compactness of the space of prices is needed. -/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {F : Table n m ℚ}
    {d π : Port n m → ℝ} {A : Assignment n m}

structure Ready (W : Wires n m) (S : Domain n m) (F : Table n m ℚ)
    (d : Port n m → ℝ) (A : Assignment n m) (π : Port n m → ℝ) : Prop where
  anti : ∀ p, π (W.rev p) = -π p
  peak : ∀ v, MaxWord (S v) (perturb F (d+π) v) (A v)

theorem Ready.start (h : Ready W S F d A π) (exchange : ∀ v, Exchange (S v) (F v))
    (ind : IndependentOn Finset.univ d) : Start W S (perturb F (d+π)) A :=
  ⟨exchange_perturb F _ exchange,h.peak,initial_generic W S F A ind h.anti⟩

def MinimalFaults (W : Wires n m) (S : Domain n m) (F : Table n m ℚ)
    (d : Port n m → ℝ) (A : Assignment n m) :=
  ∀ B ρ, Ready W S F d B ρ → (faults W A).card ≤ (faults W B).card

theorem minimize_faults (h : Ready W S F d A π) :
    ∃ B ρ, Ready W S F d B ρ ∧ MinimalFaults W S F d B := by
  classical
  let choices := Finset.univ.filter fun B => ∃ ρ, Ready W S F d B ρ
  have mem : A ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,π,h⟩
  obtain ⟨B,hB,le⟩ := choices.exists_min_image (fun B => (faults W B).card) ⟨_,mem⟩
  obtain ⟨ρ,ok⟩ := (Finset.mem_filter.mp hB).2
  exact ⟨B,ρ,ok,fun Y σ hy => le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,σ,hy⟩)⟩

theorem MinimalFaults.miss (small : MinimalFaults W S F d A)
    (h : Ready W S F d A π) (exchange : ∀ v, Exchange (S v) (F v))
    {r : Port n m} {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}
    (clear : ¬ (network W S (perturb F (d+π)) A r bad).Collision) :
    ¬ (network W S (perturb F (d+π)) A r bad).Hit := by
  intro hit
  obtain ⟨Y,_,peak,_,_,_,_,lt⟩ := hit_augment (exchange_perturb F _ exchange) h.peak hit clear
  exact (Finset.card_lt_card lt).not_ge (small Y π ⟨h.anti,peak⟩)

theorem perturb_add (F : Table n m ℚ) (d π : Port n m → ℝ) (p : Fin n → Prices ℝ m) :
    (fun v => adjust (perturb F (d+π) v) (p v)) =
      perturb F (d+(π + fun a => p a.1 a.2)) := by
  funext v X
  simp [adjust,perturb,priceScore,pay,asScalar,indicator,add_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [add_assoc]

noncomputable def inputs (N : Network (Port n m)) : Finset (Port n m) := by
  classical
  exact Finset.univ.filter N.Input

@[simp] theorem mem_inputs {N : Network (Port n m)} (p : Port n m) :
    p ∈ inputs N ↔ N.Input p := by classical simp [inputs]

theorem maximize_inputs (h : Ready W S F d A π) (r : Port n m)
    (bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2) :
    ∃ ρ, Ready W S F d A ρ ∧ ∀ σ, Ready W S F d A σ →
      (inputs (network W S (perturb F (d+σ)) A r bad)).card ≤
      (inputs (network W S (perturb F (d+ρ)) A r bad)).card := by
  classical
  let reach (σ : Port n m → ℝ) := inputs (network W S (perturb F (d+σ)) A r bad)
  let choices := Finset.univ.filter fun T => ∃ σ, Ready W S F d A σ ∧ reach σ = T
  have mem : reach π ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,π,h,rfl⟩
  obtain ⟨T,ht,le⟩ := choices.exists_max_image Finset.card ⟨_,mem⟩
  obtain ⟨ρ,ok,rfl⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨ρ,ok,fun σ hs => le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,σ,hs,rfl⟩)⟩

/-- For *each* root left over at minimum disagreement, some opposite
adjustments keeping the same tight words must produce a collision.
If no collision could be produced, a price change would strictly
enlarge a maximum set of inputs. -/
theorem MinimalFaults.collision (small : MinimalFaults W S F d A)
    (h : Ready W S F d A π) (exchange : ∀ v, Exchange (S v) (F v))
    {Z : Assignment n m} (feas : Feasible W S Z) (r : Port n m)
    (bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2) :
    ∃ ρ, Ready W S F d A ρ ∧ (network W S (perturb F (d+ρ)) A r bad).Collision := by
  by_contra absent
  have clear (σ) (ok : Ready W S F d A σ) :
      ¬ (network W S (perturb F (d+σ)) A r bad).Collision :=
    fun coll => absent ⟨σ,ok,coll⟩
  obtain ⟨ρ,ok,largest⟩ := maximize_inputs h r bad
  obtain ⟨p,anti,peak,keep,progress⟩ := advance feas (exchange_perturb F _ exchange) ok.peak
    (clear ρ ok) (small.miss ok exchange (clear ρ ok))
  let σ : Port n m → ℝ := ρ + fun a => p a.1 a.2
  have hs : Ready W S F d A σ := by
    constructor
    · intro a
      simp only [σ,Pi.add_apply,ok.anti,anti,neg_add]
    · unfold σ
      rw [← perturb_add]
      exact peak
  rw [perturb_add] at keep progress
  obtain ⟨q,new,old⟩ := (progress.resolve_left (clear σ hs)).resolve_left
    (small.miss hs exchange (clear σ hs))
  exact (Finset.card_lt_card (show
      inputs (network W S (perturb F (d+ρ)) A r bad) ⊂
      inputs (network W S (perturb F (d+σ)) A r bad) from
    ⟨fun x hx => (mem_inputs x).mpr (keep x ((mem_inputs x).mp hx)),
      fun sub => old ((mem_inputs q).mp (sub ((mem_inputs q).mpr new)))⟩)).not_ge
      (largest σ hs)

/-- A sufficient remaining search task. Prices may differ between roots.
For any chosen root we can work with the same minimum-disagreement words. -/
def ResolveCollision (W : Wires n m) (S : Domain n m) (F : Table n m ℚ) : Prop :=
  ∀ d, IndependentOn Finset.univ d → Dual.Generic S (perturb F d) →
    ∀ A, MinimalFaults W S F d A → ¬Agrees W A →
    (∀ r (bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2), ∃ ρ,
      (∀ p, ρ (W.rev p) = -ρ p) ∧ Start W S (perturb F (d+ρ)) A ∧
        (network W S (perturb F (d+ρ)) A r bad).Collision) →
    Nonempty (Terminal W S (perturb F d))

theorem dual_of_collision (exchange : ∀ v, Exchange (S v) (F v))
    {Z : Assignment n m} (feas : Feasible W S Z) (solve : ResolveCollision W S F) :
    Approx W S F := by
  apply Approx.rational (K := ℝ)
  intro ε hp
  obtain ⟨d, hi, close, gen, start⟩ := initial_state exchange feas hp
  obtain ⟨X,hX⟩ := start 0 (by simp)
  have init : Ready W S F d X 0 := ⟨by simp,hX.peak⟩
  obtain ⟨A,π,ok,small⟩ := minimize_faults init
  refine ⟨perturb F d, close, ?_⟩
  by_cases agree : Agrees W A
  · exact ⟨∅, A, (ok.start exchange hi).agreement ok.anti agree⟩
  have forced (r) (bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2) :
      ∃ ρ, (∀ p, ρ (W.rev p) = -ρ p) ∧ Start W S (perturb F (d+ρ)) A ∧
        (network W S (perturb F (d+ρ)) A r bad).Collision := by
    obtain ⟨ρ,hρ,c⟩ := small.collision ok exchange feas r bad
    exact ⟨ρ,hρ.anti,hρ.start exchange hi,c⟩
  obtain ⟨T⟩ := solve d hi gen A small agree forced
  exact ⟨T.rows,T.assignment,T.optimal⟩

end TriangleFree.Search
