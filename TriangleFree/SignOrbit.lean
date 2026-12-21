-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Binary
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

/-!
Two pairings have a common choice of alternating signs. One step of the
permutation below crosses the second pair, then the first. Its orbit and
the orbit obtained by crossing just one pair are disjoint, even when both
pairings use the same pair. This avoids a choice of cyclic listings.
-/

namespace TriangleFree.Signs

structure Pairing (P : Type*) where
  mate : P → P
  inv : Function.Involutive mate
  free : ∀ x, mate x ≠ x

namespace Pairing

variable {P : Type*} (f g : Pairing P)

def turn : Equiv.Perm P where
  toFun x := f.mate (g.mate x)
  invFun x := g.mate (f.mate x)
  left_inv x := by simp only [f.inv (g.mate x), g.inv x]
  right_inv x := by simp only [g.inv (f.mate x), f.inv x]

theorem turn_apply (x : P) : f.turn g x = f.mate (g.mate x) := rfl

theorem pow_ne (n : ℕ) (x : P) : (f.turn g ^ n) x ≠ f.mate x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (f.free x).symm
  | one =>
    rw [pow_one, turn_apply]
    exact f.inv.injective.ne (g.free x)
  | more n ih _ =>
    rw [pow_succ', Equiv.Perm.mul_apply, turn_apply]
    intro h
    have e := f.inv.injective h
    apply ih (f.turn g x)
    rw [← Equiv.Perm.mul_apply, ← pow_succ, turn_apply, f.inv]
    exact (g.inv.injective (e.trans (g.inv x).symm))

theorem separate [Finite P] (x : P) : ¬ (f.turn g).SameCycle x (f.mate x) := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact f.pow_ne g n x hn

def circuit (x : P) : Set P :=
  {y | (f.turn g).SameCycle x y ∨ (f.turn g).SameCycle (f.mate x) y}

theorem circuit_left (x : P) : f.circuit g (f.mate x) = f.circuit g x := by
  ext
  simp only [circuit, Set.mem_ofPred, f.inv x, or_comm]

theorem circuit_right (x : P) : f.circuit g (g.mate x) = f.circuit g x := by
  have eq : f.turn g (g.mate x) = f.mate x := by rw [turn_apply, g.inv]
  ext y
  change (f.turn g).SameCycle (g.mate x) y ∨ (f.turn g).SameCycle (f.turn g x) y ↔
    (f.turn g).SameCycle x y ∨ (f.turn g).SameCycle (f.mate x) y
  rw [← eq, Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_left, or_comm]

theorem circuit_nonempty (x : P) : (f.circuit g x).Nonempty :=
  ⟨x, Or.inl .rfl⟩

noncomputable def base (x : P) : P := Classical.choose (f.circuit_nonempty g x)

theorem base_congr {x y : P} (h : f.circuit g x = f.circuit g y) :
    f.base g x = f.base g y := by
  unfold base
  congr 1
  rw [h]

noncomputable def orient (x : P) : ℤ := by
  classical
  exact if (f.turn g).SameCycle x (f.base g x) then 1 else -1

theorem orient_unit (x : P) : f.orient g x = 1 ∨ f.orient g x = -1 := by
  unfold orient
  split <;> simp

theorem orient_left [Finite P] (x : P) : f.orient g (f.mate x) = - f.orient g x := by
  unfold orient
  rw [f.base_congr g (f.circuit_left g x)]
  have h : f.base g x ∈ f.circuit g x := Classical.choose_spec (f.circuit_nonempty g x)
  have excl : (f.turn g).SameCycle (f.mate x) (f.base g x) ↔
      ¬ (f.turn g).SameCycle x (f.base g x) :=
    ⟨fun h₁ h₂ => f.separate g x (h₂.trans h₁.symm), fun hn => Or.resolve_left h hn⟩
  by_cases hx : (f.turn g).SameCycle x (f.base g x)
  · rw [ite_eq_right (mt excl.mp (not_not.mpr hx)), ite_eq_left hx]
  rw [ite_eq_left (excl.mpr hx), ite_eq_right hx, neg_neg]

theorem orient_right [Finite P] (x : P) : f.orient g (g.mate x) = - f.orient g x := by
  rw [← f.orient_left g x]
  have eq : f.turn g (g.mate x) = f.mate x := by rw [turn_apply, g.inv]
  unfold orient
  rw [f.base_congr g (f.circuit_right g x), f.base_congr g (f.circuit_left g x), ← eq,
    Equiv.Perm.sameCycle_apply_left]

end Pairing
end TriangleFree.Signs
