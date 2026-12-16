-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Initial
public import TriangleFree.ParitySystem
public import TriangleFree.CycleOdd
public import TriangleFree.Frontier

@[expose] public section

/-! Initializing the dual argument on a feasible rational system.
There is one choice of perturbations for all opposite price adjustments.
The same tables enter the turn graph, the parity projection lemma and
the dual inequalities. -/
namespace TriangleFree.Search
open TriangleFree.Dual
noncomputable section

variable {n m : ℕ} {S : Domain n m} {W : Wires n m} {F : Table n m ℚ}

theorem exchange_perturb (F : Table n m ℚ) (d : Port n m → ℝ)
    (h : ∀ v, Exchange (S v) (F v)) (v : Fin n) : Exchange (S v) (perturb F d v) := by
  have lift : Exchange (S v) (liftTable ℝ F v) := by
    intro X hx Y hy i hi
    obtain ⟨j,ne,hj,ha,hb,le⟩ := h v X hx Y hy i hi
    refine ⟨j,ne,hj,ha,hb,?_⟩
    unfold liftTable
    exact_mod_cast le
  exact exchange_adjust lift (fun i => d (v,i))

structure Start (W : Wires n m) (S : Domain n m) (G : Table n m ℝ)
    (A : Assignment n m) : Prop where
  exchange : ∀ v, Exchange (S v) (G v)
  peak : ∀ v, MaxWord (S v) (G v) (A v)
  generic : Generic (tightAt S G A) (portSign A) W.rev

theorem initial_state (h : ∀ v, Exchange (S v) (F v))
    {Z : Assignment n m} (feas : Feasible W S Z) {ε : ℝ} (pos : 0 < ε) :
    ∃ d, IndependentOn Finset.univ d ∧ Close S (liftTable ℝ F) (perturb F d) ε ∧
      Dual.Generic S (perturb F d) ∧ ∀ π : Port n m → ℝ,
      (∀ p, π (W.rev p) = -π p) → ∃ A, Start W S (perturb F (d+π)) A := by
  obtain ⟨d, hi, small, gen⟩ := generic_perturbations S F pos
  refine ⟨d,hi,small,gen,fun π anti => ?_⟩
  choose A mem top using fun v =>
    (S v).exists_max_image (perturb F (d+π) v) ⟨_,feas.1 v⟩
  exact ⟨A, exchange_perturb F _ h, fun v => ⟨mem v, top v⟩,
    initial_generic W S F A hi anti⟩

namespace Start
variable {G : Table n m ℝ} {A : Assignment n m}

theorem turns (start : Start W S G A) (v : Fin n) (i j : Fin m) :
    tightAt S G A (v,i) (v,j) ↔ Turn (S v) (G v) (A v) i j := by
  constructor
  · rintro ⟨_,ne,mem,eq⟩
    exact ⟨ne,mem,fun X hx => (start.peak v).2 X hx |>.trans eq.ge⟩
  · rintro ⟨ne,mem,best⟩
    exact ⟨rfl,ne,mem,le_antisymm ((start.peak v).2 _ mem) (best _ (start.peak v).1)⟩

theorem sparse {V E : Type*} [Fintype V] (start : Start W S G A)
    (v : Port n m → V) (root : V → Port n m)
    (conn : ∀ p, Relation.EqvGen (tightAt S G A) p (root (v p)))
    (w : Port n m → E) (paired : ∀ p, w p = w (W.rev p))
    (U : Finset V) (B : Finset E)
    (used : ∀ e ∈ B, ∃ p, w p = e) (ends : ∀ p, w p ∈ B → v p ∈ U) :
    B.card ≤ U.card :=
  density start.generic (portSign_unit A) v root conn w paired U B used ends

theorem odd {k : ℕ} (start : Start W S G A) (C : CycleOdd.Trace W.rev k)
    (hk : 0 < k) (ht : ∀ i, tightAt S G A (C.left i) (C.right i)) :
    Odd (Finset.univ.filter fun i =>
      A (C.right i).1 (C.right i).2 ≠ A (W.rev (C.right i)).1 (W.rev (C.right i)).2).card :=
  C.odd_wire_count hk W.inv (fun p => A p.1 p.2) start.generic ht

theorem agreement {d π : Port n m → ℝ} (start : Start W S (perturb F (d+π)) A)
    (anti : ∀ p, π (W.rev p) = -π p) (ok : Agrees W A) :
    Dual.Exact W S (perturb F d) ∅ A := by
  have eq (v X) : priced (perturb F d) ∅ π 0 v X = perturb F (d+π) v X := by
    simp [priced, perturb, priceScore, add_mul, Finset.sum_add_distrib, add_assoc]
  let C : Certificate W S (perturb F d) ∅ :=
    { price := π
      fee := 0
      cap := fun v => perturb F (d+π) v (A v)
      anti := anti
      nonneg := fun _ _ => le_rfl
      localBound := fun v X hx => (eq v X).le.trans ((start.peak v).2 X hx) }
  have tight : Tight C A :=
    ⟨⟨fun v => (start.peak v).1, ok⟩, by simp, fun v => eq v (A v)⟩
  exact tight_bound (by simp [ValidRows,Laminar]) tight

end Start
end
end TriangleFree.Search
