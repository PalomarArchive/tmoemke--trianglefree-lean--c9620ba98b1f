-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignPair

@[expose] public section

/-!
Prescribed pairings at vertices and parity at both ends imply simultaneous
balance. Only incidences with odd degree are represented by ports.
-/

namespace TriangleFree.Signs
open Finset
variable {P A C V : Type*}

theorem Pairing.balance [Fintype P] [DecidableEq A] (f : Pairing P)
    (a : P → A) (same : ∀ p, a (f.mate p) = a p)
    (z : P → ℤ) (flip : ∀ p, z (f.mate p) = -z p)
    (i : A) : ∑ p with a p = i, z p = 0 := by
  refine sum_involution (fun p _ => f.mate p) (fun p _ => by rw [flip, add_neg_cancel])
    (fun p _ _ => f.free p) ?_ (fun p _ => f.inv p)
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,(same p).trans (mem_filter.mp hp).2⟩

theorem signs [Fintype P] [DecidableEq C] [DecidableEq V]
    (c : P → C) (v : P → V) (R : P → P → Prop)
    (ec : ∀ i, Even (univ.filter fun p => c p = i).card)
    (ev : ∀ i, Even (univ.filter fun p => v p = i).card)
    (hR : Prescription R) (same : ∀ p q, R p q → v p = v q) :
    ∃ z : P → ℤ, (∀ p, z p = 1 ∨ z p = -1) ∧
        (∀ i, ∑ p with c p = i, z p = 0) ∧
        (∀ i, ∑ p with v p = i, z p = 0) ∧
        ∀ p q, R p q → z q = -z p := by
  have empty : Prescription (fun (_ _ : P) => False) :=
    ⟨fun h => h,fun h => False.elim h,fun h => False.elim h⟩
  obtain ⟨f,hf,_⟩ := empty.pair_fibers c ec (fun _ _ h => False.elim h)
  obtain ⟨g,hg,force⟩ := hR.pair_fibers v ev same
  exact ⟨f.orient g,f.orient_unit g,f.balance c hf _ (f.orient_left g),
    g.balance v hg _ (f.orient_right g), fun p q h => by rw [← force p q h, f.orient_right]⟩

theorem odd_count (d : P → ℕ) (s : Finset P) :
    (s.filter fun p => Odd (d p)).card % 2 = (∑ p ∈ s, d p) % 2 := by
  classical
  rw [card_filter]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, Nat.add_mod, ih, ← Nat.add_mod]
    have m : (if Odd (d x) then 1 else 0) = d x % 2 := by
      simp only [Nat.odd_iff]
      split <;> omega
    rw [m, Nat.mod_add_mod]

theorem even_count [Fintype P] (d : P → ℕ) (h : Even (∑ p, d p)) :
    Even (univ.filter fun p => Odd (d p)).card := by
  rwa [Nat.even_iff, odd_count, ← Nat.even_iff]

theorem unique_companion {s : Finset P} {x y z : P}
    (h : s.card ≤ 2) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  classical
  have small : (s.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
  exact card_le_one.mp small y (mem_erase.mpr ⟨xy.symm,hy⟩)
    z (mem_erase.mpr ⟨xz.symm,hz⟩)

end TriangleFree.Signs
