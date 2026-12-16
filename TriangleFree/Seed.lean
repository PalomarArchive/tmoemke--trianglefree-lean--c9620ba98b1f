-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Changes
public import TriangleFree.Tariff

@[expose] public section

/-!
Variation values change by the price of their total change vector.
The price vanishes on balanced vectors at every legal tariff. At the
initial system, independence forces every change of value zero to
vanish even without assuming balance.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ}
  {p : Port n m → ℝ} {x : Port n m → ℤ} {a : ℝ}

def blank (W : Wires n m) : Layout (Port n m) where
  wire := W.rev
  inv := W.inv
  groups := ∅
  apart := by simp
  present := by simp
  fixed := by simp

noncomputable def shift (G : Table n m ℝ) (p : Port n m → ℝ) : Table n m ℝ :=
  fun v X => G v X + priceScore p v X

theorem shift_eval (G : Table n m ℝ) (p : Port n m → ℝ) (A : Assignment n m) :
    eval A (shift G p) = eval A G + eval A (priceScore p) := by
  simp only [eval,shift,Finset.sum_add_distrib]

theorem shift_zero (G : Table n m ℝ) : shift G 0 = G := by
  funext v X
  simp [shift,priceScore]

theorem shift_add (G : Table n m ℝ) (p q : Port n m → ℝ) :
    shift (shift G p) q = shift G (p+q) := by
  funext v X
  simp only [shift,priceScore,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_assoc]

theorem shift_exchange (ex : ∀ v, Exchange (S v) (G v))
    (p : Port n m → ℝ) (v) : Exchange (S v) (shift G p v) :=
  exchange_adjust (ex v) (fun j => p (v,j))

theorem price_change (p : Port n m → ℝ) (X Y : Assignment n m) :
    price p (change X Y) = eval X (priceScore p) - eval Y (priceScore p) := by
  rw [price,Fintype.sum_prod_type,eval,eval,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [priceScore,priceScore,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [change,indicator,apply_ite Int.cast,sub_mul,mul_comm]

/-- Remove all active prices from a variation, with its sign and
its exact value. No balance condition is used in this step. -/
theorem Changes.undo (var : Changes S (shift G p) x a) :
    Changes S G x (a - price p x) := by
  induction var with
  | zero => simpa [price] using Changes.zero (S := S) (G := G)
  | pair X Y hx hy =>
    rw [shift_eval,shift_eval,price_change,add_sub_add_comm,add_sub_cancel_right]
    exact .pair X Y hx hy
  | add _ _ u v =>
    simpa only [price,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,
      sub_add_sub_comm] using u.add v
  | scale k _ u =>
    simpa only [price,Pi.smul_apply,smul_eq_mul,Int.cast_mul,zsmul_eq_mul,
      mul_sub,Finset.mul_sum,mul_assoc] using u.scale k

theorem Layout.regular_shift {L : Layout (Port n m)} (h : L.Regular S G) (hp : L.Legal p) :
    L.Regular S (shift G p) := by
  intro x var bal
  have u := var.undo
  rw [L.cancel hp bal, sub_zero] at u
  exact h x u bal

theorem Changes.rational {F : Table n m ℚ} (var : Changes S (liftTable ℝ F) x a) :
    ∃ q : ℚ, (q : ℝ) = a := by
  induction var with
  | zero => exact ⟨0, Rat.cast_zero⟩
  | pair X Y _ _ =>
    exact ⟨eval X F - eval Y F,by rw [Rat.cast_sub,lift_eval,lift_eval]⟩
  | add _ _ u v =>
    obtain ⟨r,hr⟩ := u
    obtain ⟨s,hs⟩ := v
    exact ⟨r+s,by rw [Rat.cast_add,hr,hs]⟩
  | scale k _ u =>
    obtain ⟨r,hr⟩ := u
    exact ⟨k*r,by simp [hr]⟩

theorem Changes.initial_zero {F : Table n m ℚ} {d : Port n m → ℝ}
    (ind : IndependentOn Finset.univ d) (var : Changes S (perturb F d) x 0) : x = 0 := by
  change Changes S (shift (liftTable ℝ F) d) x 0 at var
  obtain ⟨r,hr⟩ := var.undo.rational
  have vanish := ind r (fun i => (x i : ℚ)) (by simp [hr,price])
  funext i
  exact_mod_cast vanish.2 i (Finset.mem_univ _)

theorem seed (W : Wires n m) (S : Domain n m) (F : Table n m ℚ)
    {d : Port n m → ℝ} (ind : IndependentOn Finset.univ d) :
    (blank W).Regular S (perturb F d) := by
  intro x var _ p
  rw [Changes.initial_zero ind var]
  simp

end TriangleFree.Search
