-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCreditGate
public import TriangleFree.TurnPathSumNet
public import TriangleFree.SlotProject

@[expose] public section

/-! The integer whose parity is recorded at a hub is linear on edge
words, counting a chord once at each hub. Its coefficients are obtained
on singleton words. Internal auxiliary partners have coefficient zero. -/
namespace TriangleFree.Forest.Model
open Graph Finset Wiring TurnPath
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (v : Fin n)

noncomputable def trackLoad (X : Word m) : ℕ :=
  (P.fan T X e v).card + (X e).toNat + (P.routed T X e).card

noncomputable def trackTips (X : Word m) : ℕ :=
  tips e v (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2)

theorem trackLoad_sum (l : P.Laws) (X : Word m) :
    P.trackLoad T e v X = ∑ j, P.trackLoad T e v (Graph.single j) * (X j).toNat := by
  have side : WordLinear (fun X => ((P.fan T X e v).card : ℚ)) := by
    simpa using WordLinear.masked (fun X => P.fan T X e v) (spokeId e v)
      (fun _ => 1) (P.fan_mask T e v)
  have lin := (side.add (WordLinear.bitAt e)).add (P.routed_linear T l e)
  apply Nat.cast_injective (R := ℚ)
  have bits (a : Bool) : (a.toNat : ℚ) = bit a := by cases a <;> simp [bit]
  simp only [trackLoad,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,bits]
  exact (lin X).symm

theorem trackLoad_delta (l : P.Laws) (M N : Word m)
    (s : Fin m → ℤ)
    (co : ∀ j, |s j| = if M j ≠ N j then (P.trackLoad T e v (Graph.single j) : ℤ) else 0)
    (t : Fin m → Fin m) (A : Finset (Fin m)) :
    (P.trackLoad T e v (blend M N t A) : ZMod 2) - (P.trackLoad T e v M : ZMod 2) =
      ((∑ j with t j ∈ A, s j : ℤ) : ZMod 2) := by
  rw [P.trackLoad_sum T e v l,P.trackLoad_sum T e v l,Nat.cast_sum,Nat.cast_sum,
    ← sum_sub_distrib,sum_filter,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hit : t j ∈ A
  · rw [ite_eq_left hit,blend,ite_eq_left hit]
    have eq : (s j : ZMod 2) = (|s j| : ℤ) := by
      rcases le_total 0 (s j) with pos|neg
      · rw [abs_of_nonneg pos]
      rw [abs_of_nonpos neg,Int.cast_neg]
      exact (ZMod.neg_eq_self_mod_two _).symm
    rw [eq,co]
    cases M j <;> cases N j <;>
      simp [ZMod.neg_eq_self_mod_two]
  simp [blend,hit]

end TriangleFree.Forest.Model
