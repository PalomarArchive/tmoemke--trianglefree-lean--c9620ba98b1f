-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReserveCases

@[expose] public section

/-! A packet changes at most two units of degree. Opposite units cancel
when two packets are joined. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ}

def Step (z : Vec n) : Prop :=
  (∀ v, ∃ t : ℤ, z v = t) ∧ (∑ v, |z v|) ≤ 2

def EvenStep (z : Vec n) : Prop :=
  ∃ t : ℤ, (∑ v, z v) = 2 * (t : ℚ)

def Fits (z total : Vec n) : Prop :=
  ∀ v, min 0 (total v) ≤ z v ∧ z v ≤ max 0 (total v)

theorem Step.fuse {x y : Vec n} (a : Step x) (b : Step y) (i : Fin n)
    (h : x i < 0) (k : 0 < y i) : Step (x + y) := by
  constructor
  · intro j
    obtain ⟨p,hp⟩ := a.1 j
    obtain ⟨q,hq⟩ := b.1 j
    exact ⟨p+q, by simp [hp,hq]⟩
  obtain ⟨p,hp⟩ := a.1 i
  obtain ⟨q,hq⟩ := b.1 i
  rw [hp] at h
  rw [hq] at k
  have p' : p < 0 := by exact_mod_cast h
  have q' : 0 < q := by exact_mod_cast k
  have hx : x i ≤ -1 := hp.le.trans (by exact_mod_cast (show p ≤ -1 by omega))
  have hy : 1 ≤ y i := (show (1:ℚ) ≤ q by exact_mod_cast q').trans hq.ge
  have hit : |x i + y i| + 2 ≤ |x i| + |y i| := by
    rw [abs_of_neg (show x i < 0 by linarith), abs_of_pos (show 0 < y i by linarith)]
    rcases le_total 0 (x i+y i) with hi|hi
    · rw [abs_of_nonneg hi]; linarith
    · rw [abs_of_nonpos hi]; linarith
  have sub : ∑ j ∈ univ.erase i, |x j + y j| ≤ ∑ j ∈ univ.erase i, (|x j|+|y j|) :=
    sum_le_sum fun _ _ => abs_add_le _ _
  rw [sum_add_distrib] at sub
  have ax := a.2
  have ay := b.2
  rw [← add_sum_erase _ _ (mem_univ i)] at ax ay ⊢
  simp only [Pi.add_apply]
  linarith

end TriangleFree.Forest
