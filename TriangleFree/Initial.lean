-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualGeneric
public import TriangleFree.Pseudoforest

@[expose] public section

/-! Initial genericity for the search graph. The charges on the two
ends of a wire are allowed to be arbitrary opposite real numbers.
For a tight turn the total additive price change is rational. This
property extends to integer combinations of turns. -/
namespace TriangleFree.Search
open TriangleFree.Dual
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P]
  {R : P → P → Prop} {s : P → ℤ}

def price (d : P → ℝ) (z : P → ℤ) := ∑ p, (z p : ℝ) * d p

theorem variation_price (d : P → ℝ) (h : ∀ i j, R i j →
    ∃ a : ℚ, (a : ℝ) = (s i : ℝ) * d i + (s j : ℝ) * d j)
    {z : P → ℤ} (hz : Variation R s z) : ∃ a : ℚ, (a : ℝ) = price d z := by
  induction hz with
  | zero => exact ⟨0, by simp [price]⟩
  | @turn p q h' =>
    obtain ⟨a,ha⟩ := h p q h'
    refine ⟨a, ?_⟩
    rw [ha]
    simp [price, unit, apply_ite Int.cast, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite]
  | add _ _ u v =>
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := v
    exact ⟨a+b, by simp [ha, hb, price, add_mul, Finset.sum_add_distrib]⟩
  | scale c _ u =>
    obtain ⟨a,ha⟩ := u
    exact ⟨c*a, by simp [ha, price, Finset.mul_sum, mul_assoc]⟩

omit [DecidableEq P] in
theorem balanced_price {σ : P → P} (inv : Function.Involutive σ)
    (d π : P → ℝ) (anti : ∀ p, π (σ p) = -π p)
    (z : P → ℤ) (bal : ∀ p, z p = z (σ p)) : price (d + π) z = price d z := by
  simp only [price, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_left]
  refine Finset.sum_ninvolution σ ?_ ?_ (fun _ => Finset.mem_univ _) inv
  · intro p
    rw [bal p, anti, mul_neg, add_neg_cancel]
  · intro p hn eq
    have e := anti p
    rw [eq] at e
    exact hn (by rw [show π p = 0 by linarith, mul_zero])

theorem generic_of_prices {σ : P → P} (inv : Function.Involutive σ)
    {d π : P → ℝ} (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (σ p) = -π p)
    (tight : ∀ i j, R i j → ∃ a : ℚ, (a : ℝ) =
      (s i : ℝ) * (d+π) i + (s j : ℝ) * (d+π) j) : Generic R s σ := by
  intro z hz bal p
  obtain ⟨a,ha⟩ := variation_price _ tight hz
  rw [balanced_price inv d π anti z bal] at ha
  have zero := ind (-a) (fun i => (z i : ℚ)) (by simp [ha, price])
  have e : z p = 0 := by exact_mod_cast zero.2 p (Finset.mem_univ _)
  simp [e]

variable {n m : ℕ}

def dir (X : Word m) (i : Fin m) : ℤ := if X i then -1 else 1

def portSign (A : Assignment n m) (p : Port n m) := dir (A p.1) p.2

theorem portSign_unit (A : Assignment n m) (p : Port n m) :
    portSign A p * portSign A p = 1 := by unfold portSign dir; split <;> norm_num

def tightAt (S : Domain n m) (G : Table n m ℝ) (A : Assignment n m)
    (p q : Port n m) : Prop :=
  p.1 = q.1 ∧ p.2 ≠ q.2 ∧ flip (A p.1) p.2 q.2 ∈ S p.1 ∧
  G p.1 (flip (A p.1) p.2 q.2) = G p.1 (A p.1)

theorem port_change (d : Port n m → ℝ) (v : Fin n) (X : Word m)
    {i j : Fin m} (ne : i ≠ j) :
    priceScore d v (flip X i j) - priceScore d v X =
      (dir X i : ℝ) * d (v,i) + (dir X j : ℝ) * d (v,j) := by
  unfold priceScore
  rw [← Finset.sum_sub_distrib]
  have term (k : Fin m) :
      d (v,k) * indicator (flip X i j k) - d (v,k) * indicator (X k) =
        (if k = i then (dir X i : ℝ) * d (v,i) else 0) +
        (if k = j then (dir X j : ℝ) * d (v,j) else 0) := by
    by_cases e : k = i
    · subst k; cases a : X i <;> simp [flip, dir, indicator, a, ne]
    by_cases f : k = j
    · subst k; cases a : X j <;> simp [flip, dir, indicator, a, ne.symm]
    simp [flip,e,f]
  simp [term, Finset.sum_add_distrib]

/-- Every turn component of the initial system is covered at once,
uniformly over the choice of opposite adjustments. -/
theorem initial_generic (W : Wires n m) (S : Domain n m) (F : Table n m ℚ)
    (A : Assignment n m) {d π : Port n m → ℝ} (ind : IndependentOn Finset.univ d)
    (anti : ∀ p, π (W.rev p) = -π p) :
    Generic (tightAt S (perturb F (d+π)) A) (portSign A) W.rev := by
  apply generic_of_prices W.inv ind anti
  rintro ⟨v,i⟩ ⟨u,j⟩ ⟨gate,ne,_,e⟩
  change v = u at gate
  subst u
  refine ⟨F v (A v) - F v (flip (A v) i j), ?_⟩
  simp only [perturb] at e
  simp only [Rat.cast_sub, portSign]
  rw [← port_change (d+π) v (A v) ne]
  linarith

end
end TriangleFree.Search
